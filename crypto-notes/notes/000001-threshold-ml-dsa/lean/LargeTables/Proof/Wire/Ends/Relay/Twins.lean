import LargeTables.Proof.Wire.Ends.Relay.TwinTools
import LargeTables.Proof.Wire.Ends.Always.Frame

/-! # The last board and the translator make up one message, and open the same streams -/
noncomputable section
namespace LargeTables.Wire.Ends.Relay
open Common Common.KeyOnly Finset Function Classical
open MoulinTables (Name Item)
open MoulinCores (Chal)
variable {p : Profile} {R : Rings p} {C C' : Finset p.Party}

variable (C C') in
/-- The code of the translator after its calls of the game, at step 2 and at step 3. -/
def tailNumber (M : Notes R) (j : p.Party) (o : Open p) (D : Option (List Long)) : Relay R (Option (Message R) × Notes R) := do
  let total ← if D.isSome then keysOf C o.view.list.signers .wrap o.view 0 else sample (unif (Terms R))
  let (m, M) ← M.fake C o.chals j (.number o.view) total
  (some m, ·) <$> D.elim (pure M) (M.unwrap C C' o)
variable (C C') in
def tailRelease (M : Notes R) (j : p.Party) (o : Open p) (z : Fin 16 → Option (Option (Vec 5 Fq))) : Relay R (Option (Message R) × Notes R) := do
  let v := o.view; let S := v.list.signers
  let u ← sample ((Label.release v).any R)
  let total : Fin 16 → Terms R × Terms R ← each 16 fun i => match z i with
    | some (some _) => (·, (u i).2) <$> keysOf C S .lock v i
    | some none => ((u i).1, ·) <$> keysOf C S .next v i
    | none => pure (u i)
  let (m, M) ← M.fake C o.chals j (.release v) total
  (some m, ·) <$> (List.finRange 16).foldlM (fun (M : Notes R) i => (z i).join.elim (pure M) (M.unlock C C' o i)) M
variable (C) in
/-- The outcome of a message on both sides. The notes gain the positions in P as passed. -/
structure Sent (B : Rec R) (M : Notes R) (j : p.Party) (l : Label p) (J : Job R) (chals : List Chal) (P : Set (Listing p × ℕ))
    (r : (l.Msg R × l.Shut R) × Mem R) (r' : Option (Message R) × Notes R) : Prop where
  message : r'.1 = some ⟨l, r.1⟩
  alike : Alike (B.sent C j l J chals) r.2 r'.2
  (desk : r'.2.desk = M.desk) (shared : r'.2.shared = M.shared) (named : r'.2.named = M.named) (sums : r'.2.sums = M.sums) (toss : r'.2.toss = M.toss)
  passed : r'.2.passed = M.passed ∪ P
/-- The job reads the matrix and the points of the translator, on the items that meet P. -/
def Reads (J : Job R) (M : Notes R) (P : Item → Prop) : Prop := J.A = M.desk.matrix ∧ ∀ c, J.mine c = only P (M.desk.mine c)

variable {B : Rec R} {N : Mem R} {M : Notes R} {j : p.Party} {J : Job R} {chals : List Chal}
/-- The notes after a message was made up. -/
def kept (M : Notes R) (j : p.Party) (l : Label p) (m : l.Msg R) (z : l.Shut R) : Notes R := { M with
  who := update M.who l (insert j (M.who l)), sent := update M.sent l (update (M.sent l) j m), shut := update M.shut l (update (M.shut l) j z) }
theorem sent_who₀ (l : Label p) : (B.sent C j l J chals).who = update B.who l (insert j (B.who l)) := by cases l <;> rfl
theorem alike_kept (al : Alike B N M) (l m z) : Alike (B.sent C j l J chals) (N.keep j l m z) (kept M j l m z) :=
  ⟨by rw [sent_who₀, ← al.who]; rfl, by simp only [kept, Mem.keep, al.sent], by simp only [kept, Mem.keep, al.shut], al.opened, al.set⟩
variable (C) in
/-- The terms that the translator makes up. -/
def made (M : Notes R) (j : p.Party) (l : Label p) (total u : l.Msg R) : l.Msg R := l.gather j fun O => if M.Last C l O j then
  total - ∑ i ∈ O ∩ C, (M.desk.mine i).term i M.desk.matrix 0 l O - ∑ i ∈ (O \ C).erase j, M.sent l i else u
theorem fake_eq (ch : List Chal) (l : Label p) (total : l.Msg R) : M.fake C ch j l total = sample (l.any R) >>= fun u => sample (l.noise R) >>= fun z =>
    bodies j l >>= fun b => pure (⟨l, (made C M j l total u, z) + b⟩, kept M j l (made C M j l total u) z) := rfl
theorem front {β β' : Type} {Rel : β → β' → Prop} {l : Label p} {total total' : l.Msg R} (ch : List Chal)
    (e : ∀ u, completed C B N j l J total u = made C M j l total' u) {f : l.Msg R × l.Shut R → Mem R → Ops R β} {f' : Message R × Notes R → Relay R β'}
    (h : ∀ x m z, Twin C C' Rel (f x (N.keep j l m z)) (f' (⟨l, x⟩, kept M j l m z))) :
    Twin C C' Rel (sample (l.any R) >>= fun u => sample (l.noise R) >>= fun z => bodiesO j l >>= fun b =>
      f ((completed C B N j l J total u, z) + b) (N.keep j l (completed C B N j l J total u) z)) (M.fake C ch j l total' >>= f') := by
  rw [fake_eq, LawfulMonad.bind_assoc]
  refine (Twin.sample _).same fun u => ?_
  rw [LawfulMonad.bind_assoc]
  refine (Twin.sample _).same fun z => ?_
  rw [LawfulMonad.bind_assoc]
  refine (twin_bodies j l).same fun b => ?_
  rw [LawfulMonad.pure_bind, e u]
  exact h _ _ z
variable (C C') in
/-- What the board sets after a message. -/
def later (j : p.Party) (J : Job R) (chals : List Chal) (B : Rec R) (M : Mem R) : Label p → Ops R (Mem R)
  | .number v => if B.Last C (.number v) v.list.signers j ∧ v.toss = some J.coin then byTraces J chals v >>= fun y => unwrapO C C' J chals v y M else pure M
  | .release v => (List.finRange 16).foldlM (fun M (i : Fin 16) => if B.Shows C J chals j v i.val ∧ J.Passes v i then unlockO C C' J chals v i M else pure M) M
  | _ => pure M
theorem lockSend_eq (l : Label p) : lockSend C C' byTraces j l J chals B N = namedTotal C B j J chals l >>= fun total => sample (l.any R) >>= fun u =>
    sample (l.noise R) >>= fun z => bodiesO j l >>= fun b =>
      (fun N' => ((completed C B N j l J total u, z) + b, N')) <$> later C C' j J chals B (N.keep j l (completed C B N j l J total u) z) l := by
  unfold lockSend
  refine bind_congr fun total => bind_congr fun u => bind_congr fun z => bind_congr fun b => ?_
  cases l with
  | number v => dsimp only [later]; split_ifs <;> simp only [map_eq_pure_bind, LawfulMonad.bind_assoc]
  | release v => simp only [later, map_eq_pure_bind]
  | _ => rfl
/-- A message, from its total and from what is set after it. -/
theorem send_twin {γ : Type} {l : Label p} {P} {c : Relay R γ} {tot : γ → l.Msg R} (ch : List Chal) {k : Notes R → Relay R (Notes R)}
    (a : Twin C C' (fun t t' => ∀ u, completed C B N j l J t u = made C M j l (tot t') u) (namedTotal C B j J chals l) c)
    (b : ∀ m z, Twin C C' (fun N' M' => ∀ x, Sent C B M j l J chals P (x, N') (some ⟨l, x⟩, M')) (later C C' j J chals B (N.keep j l m z) l) (k (kept M j l m z))) :
    Twin C C' (Sent C B M j l J chals P) (lockSend C C' byTraces j l J chals B N)
      (c >>= fun t => M.fake C ch j l (tot t) >>= fun x => (fun M' => (some x.1, M')) <$> k x.2) := by
  rw [lockSend_eq]
  exact a.bind fun t t' e => front (f := fun x N' => (fun N'' => (x, N'')) <$> later C C' j J chals B N' l) ch e fun x m z => (b m z).map fun _ _ s => s x
theorem idle_eq (X : Relay R (Message R × Notes R)) :
    Prod.map some id <$> X = (pure () : Relay R Unit) >>= fun _ => X >>= fun x => (fun M' => (some x.1, M')) <$> (pure x.2 : Relay R (Notes R)) := by
  rw [LawfulMonad.pure_bind, map_eq_pure_bind]; rfl
theorem sent_kept (al : Alike B N M) (l m z x) : Sent C B M j l J chals ∅ (x, N.keep j l m z) (some ⟨l, x⟩, kept M j l m z) :=
  ⟨rfl, alike_kept al _ m z, rfl, rfl, rfl, rfl, rfl, (Set.union_empty _).symm⟩
theorem made_eq (al : Alike B N M) {l : Label p} {total : l.Msg R}
    (h : ∀ i O, (J.mine i).term i J.A 0 l O = (M.desk.mine i).term i M.desk.matrix 0 l O) (u) :
    completed C B N j l J total u = made C M j l total u := by
  simp only [completed, made, h, Notes.Last, Rec.Last, al.who, al.sent]
theorem at_all {v : View p} {i : ℕ} (h : i < v.list.positions.length) :
    Item.attempt (position v i).attempt ∈ Listing.all v.list ∧ Item.kit (position v i).kit ∈ Listing.all v.list := mem_all_at h
theorem coin_all (l : Listing p) : Item.coin l.coin ∈ l.all := List.mem_cons_self
theorem masked_only {P : Item → Prop} (m : Mine R) {a κ} (ha : P (.attempt a)) (hκ : P (.kit κ)) (c) : (only P m).masked a κ c = m.masked a κ c := by
  simp only [Mine.masked, only, if_pos ha, if_pos hκ]
theorem response_only {P : Item → Prop} (m : Mine R) {a} (ha : P (.attempt a)) (c) : (only P m).response a c = m.response a c := by
  simp only [Mine.response, only, if_pos ha]
theorem twin_commit {a : Name} (al : Alike B N M) (rd : Reads J M (· = .attempt a)) (h : M.sums a = J.sums C a) :
    Twin C C' (Sent C B M j (.commit a) J chals ∅) (lockSend C C' byTraces j (.commit a) J chals B N)
      (Prod.map some id <$> M.fake C [] j (.commit a) (M.sums a)) := by
  rw [h, idle_eq]
  refine send_twin (l := .commit a) (c := pure ()) (tot := fun _ => J.sums C a) (k := pure) [] (Twin.pure (a := J.sums C a) fun u => ?_)
    fun m z => .pure (sent_kept al _ m z)
  exact made_eq al (fun i O => by simp only [Mine.term, rd.1, rd.2, only, if_true]) u
theorem twin_list {l : Listing p} {total : R.K} (al : Alike B N M) (rd : Reads J M (· ∈ l.all))
    (h : B.Last C (.list l) l.signers j → total = R.enc J.coin) :
    Twin C C' (Sent C B M j (.list l) J chals ∅) (lockSend C C' byTraces j (.list l) J chals B N) (Prod.map some id <$> M.fake C [] j (.list l) total) := by
  rw [idle_eq]
  refine send_twin (l := .list l) (c := pure ()) (tot := fun _ => total) (k := pure) [] (.pure fun u => ?_) fun m z => .pure (sent_kept al _ m z)
  rw [made_eq al fun i O => by simp only [Mine.term, rd.2, only, if_pos (coin_all l)]]
  simp only [made, Label.gather]
  exact ite_congr rfl (fun e => by rw [h (by simpa only [Notes.Last, Rec.Last, al.who] using e)]) fun _ => rfl
/-- The notes differ in opened points, set values and passed positions alone. -/
def Rest (M M' : Notes R) : Prop := M' = { M with opened := M'.opened, set := M'.set, passed := M'.passed }
theorem numbers_eq {v : View p} (rd : Reads J M (· ∈ v.list.all)) (y : Fin 16 → R.long.P) (l : p.Party) :
    J.numbersOf C' chals v y l = fun i : Fin 16 => if i.val < v.list.positions.length then
      R.long.fill {R.base} C' (fun _ => y i) (fun c => (M.desk.mine c).numbers chals v i) l else 0 := by
  funext i
  refine ite_congr rfl (fun hi => congrArg (R.long.fill {R.base} C' _ · l) (funext fun c => ?_)) fun _ => rfl
  simp only [Mine.numbers, if_pos hi, rd.2, masked_only _ (P := (· ∈ v.list.all)) (at_all hi).1 (at_all hi).2]
theorem twin_unwrap {B' : Rec R} {v : View p} (al : Alike B' N M) (rd : Reads J M (· ∈ v.list.all)) :
    Twin C C' (fun N' M' => Alike B' N' M' ∧ Rest M M' ∧ M'.passed = M.passed) (byTraces J chals v >>= fun y => unwrapO C C' J chals v y N)
      (M.unwrap C C' ⟨v, chals⟩ (J.numbers chals)) := by
  refine Twin.same (Twin.each fun i => Twin.sample _) fun y => ?_
  have e := funext (numbers_eq (C' := C') (chals := chals) rd y)
  rw [unwrapO, e]
  refine Twin.foldlM (Rel := fun _ N' M' => Alike B' N' M' ∧ Rest M M' ∧ M'.passed = M.passed) (k := []) _ (fun _ l N' M' s => ?_)
    ⟨⟨al.who, al.sent, al.shut, by simp only [al.opened], al.set⟩, rfl, rfl⟩
  refine (Twin.look (.key .wrap v 0 l)).same fun k => (twin_macs v l _).same fun m => .pure ⟨⟨s.1.who, s.1.sent, s.1.shut, s.1.opened, ?_⟩, ?_, s.2.2⟩
  · simp only [s.1.set, s.1.shut]
  · have := s.2.1; rw [Rest] at this ⊢; rw [this]
theorem Rest.sent {l : Label p} {P m z x N' M'} (a : Alike (B.sent C j l J chals) N' M') (r : Rest (kept M j l m z) M') (q : M'.passed = M.passed ∪ P) :
    Sent C B M j l J chals P (x, N') (some ⟨l, x⟩, M') := by
  rw [Rest] at r
  exact ⟨rfl, a, by rw [r]; rfl, by rw [r]; rfl, by rw [r]; rfl, by rw [r]; rfl, by rw [r]; rfl, q⟩
theorem twin_number {v : View p} {D : Option (List Long)} (al : Alike B N M) (rd : Reads J M (· ∈ v.list.all)) (ne : v.list.positions ≠ [])
    (h : D = if B.Last C (.number v) v.list.signers j ∧ v.toss = some J.coin then some (J.numbers chals) else none) :
    Twin C C' (Sent C B M j (.number v) J chals ∅) (lockSend C C' byTraces j (.number v) J chals B N) (tailNumber C C' M j ⟨v, chals⟩ D) := by
  have pos : 0 < v.list.positions.length := List.length_pos_iff.2 ne
  have tm (t) := made_eq (C := C) (j := j) (J := J) (l := .number v) (total := t) al fun i O => by
    simp only [Mine.term, rd.2, only, if_pos (coin_all v.list), if_pos (at_all pos).1]
  have e : tailNumber C C' M j ⟨v, chals⟩ D = (if D.isSome then keysOf C v.list.signers .wrap v 0 else sample (unif (Terms R))) >>= fun t =>
      M.fake C chals j (.number v) t >>= fun x => (fun M' => (some x.1, M')) <$> D.elim (pure x.2) (x.2.unwrap C C' ⟨v, chals⟩) := by
    simp only [tailNumber]; split_ifs <;> rfl
  rw [e]
  refine send_twin (l := .number v) (tot := id) (k := fun M => D.elim (pure M) (M.unwrap C C' ⟨v, chals⟩)) chals ?_ fun m z => ?_
  · refine Twin.mono (Rel := Eq) (.ite (by rw [h]; split_ifs with c <;> simp [c]) (fun _ => twin_keys _ _ _ _) fun _ => Twin.sample _) ?_
    rintro t _ rfl u; exact tm t u
  · rw [h, later]
    split_ifs
    · exact (twin_unwrap (alike_kept al _ m z) rd).mono fun _ _ s x => Rest.sent s.1 s.2.1 (s.2.2.trans (Set.union_empty _).symm)
    · exact .pure (sent_kept al _ m z)
theorem twin_unlock {B' : Rec R} {v : View p} {i : Fin 16} (al : Alike B' N M) (rd : Reads J M (· ∈ v.list.all)) (hi : i.val < v.list.positions.length) :
    Twin C C' (fun N' M' => Alike B' N' M' ∧ Rest M M' ∧ M'.passed = insert (v.list, i.val) M.passed) (unlockO C C' J chals v i N)
      (M.unlock C C' ⟨v, chals⟩ i (J.resp i (chals.getD i 0))) := by
  have e (l) : J.responseAt C' chals v i l =
      bundled (R := R) C' (J.resp i (chals.getD i 0)) (fun c => (M.desk.mine c).response (position v i).attempt (chals.getD i 0)) l := by
    simp only [Job.responseAt, rd.2, response_only _ (P := (· ∈ v.list.all)) (at_all hi).1]
  simp only [unlockO, e]
  refine Twin.foldlM (Rel := fun _ N' M' => Alike B' N' M' ∧ Rest M M' ∧ M'.passed = insert (v.list, i.val) M.passed) (k := []) _ (fun _ l N' M' s => ?_)
    ⟨⟨al.who, al.sent, al.shut, al.opened, al.set⟩, rfl, rfl⟩
  refine (Twin.look (.key .lock v i l)).same fun k => .pure ⟨⟨s.1.who, s.1.sent, s.1.shut, s.1.opened, ?_⟩, ?_, s.2.2⟩
  · simp only [s.1.set, s.1.shut]
  · have := s.2.1; rw [Rest] at this ⊢; rw [this]
theorem made_release {v : View p} (al : Alike B N M) (rd : Reads J M (· ∈ v.list.all)) (len : v.sent ≤ v.list.positions.length) (t u) :
    completed C B N j (.release v) J t u = made C M j (.release v) t u := by
  have tm (c O) (i : Fin 16) (h : Released v i) : ((J.mine c).term c J.A 0 (.release v) O : Fin 16 → Terms R × Terms R) i =
      ((M.desk.mine c).term c M.desk.matrix 0 (.release v) O : Fin 16 → Terms R × Terms R) i := by
    have hi := h.2.trans_le len
    simp only [Mine.term, rd.2, only, if_pos (at_all hi).1, if_pos (at_all hi).2]
  have one (i : Fin 16) (h : Released v i) (O) : ((if B.Last C (.release v) O j then t - ∑ c ∈ O ∩ C, (J.mine c).term c J.A 0 (.release v) O -
        ∑ c ∈ (O \ C).erase j, N.sent (.release v) c else u : Label.Msg R (.release v)) : Fin 16 → Terms R × Terms R) i =
      ((if M.Last C (.release v) O j then t - ∑ c ∈ O ∩ C, (M.desk.mine c).term c M.desk.matrix 0 (.release v) O -
        ∑ c ∈ (O \ C).erase j, M.sent (.release v) c else u : Label.Msg R (.release v)) : Fin 16 → Terms R × Terms R) i := by
    have c' : M.Last C (.release v) O j ↔ B.Last C (.release v) O j := by simp only [Notes.Last, Rec.Last, al.who]
    by_cases c : B.Last C (.release v) O j
    · rw [if_pos c, if_pos (c'.2 c), al.sent]
      let ev : Label.Msg R (.release v) →+ Terms R × Terms R := Pi.evalAddMonoidHom (fun _ : Fin 16 => Terms R × Terms R) i
      have k (X Y Z : Label.Msg R (.release v)) (e : ev X = ev Y) : ev (t - X - Z) = ev (t - Y - Z) := by simp only [map_sub, e]
      exact k _ _ _ (by rw [map_sum, map_sum]; exact sum_congr rfl fun c _ => tm c O i h)
    · rw [if_neg c, if_neg (mt c'.1 c)]
  funext i
  simp only [completed, made, Label.gather]
  exact Prod.ext (funext fun l => ite_congr rfl (fun h => by rw [one i h.1]) fun _ => rfl) (funext fun l => ite_congr rfl (fun h => by rw [one i h.1]) fun _ => rfl)
theorem twin_release {v : View p} {z : Fin 16 → Option (Option (Vec 5 Fq))} (al : Alike B N M) (rd : Reads J M (· ∈ v.list.all))
    (len : v.sent ≤ v.list.positions.length)
    (h : ∀ i : Fin 16, z i = if B.Shows C J chals j v i then some (if J.Passes v i then some (J.resp i (chals.getD i 0)) else none) else none) :
    Twin C C' (Sent C B M j (.release v) J chals {y | ∃ i : Fin 16, B.Shows C J chals j v i ∧ J.Passes v i ∧ y = (v.list, i.val)})
      (lockSend C C' byTraces j (.release v) J chals B N) (tailRelease C C' M j ⟨v, chals⟩ z) := by
  have e : tailRelease C C' M j ⟨v, chals⟩ z = (sample ((Label.release v).any R) >>= fun u => each 16 fun i => (match z i with
      | some (some _) => (·, (u i).2) <$> keysOf C v.list.signers .lock v i
      | some none => ((u i).1, ·) <$> keysOf C v.list.signers .next v i
      | none => pure (u i) : Relay R (Terms R × Terms R))) >>= fun t => M.fake C chals j (.release v) t >>= fun x => (fun M' => (some x.1, M')) <$>
        (List.finRange 16).foldlM (fun (M : Notes R) i => (z i).join.elim (pure M) (M.unlock C C' ⟨v, chals⟩ i)) x.2 := by
    rw [LawfulMonad.bind_assoc]; rfl
  rw [e]
  refine send_twin (l := .release v) (tot := id)
    (k := (List.finRange 16).foldlM fun (M : Notes R) i => (z i).join.elim (pure M) (M.unlock C C' ⟨v, chals⟩ i)) chals ?_ fun m w => ?_
  · refine Twin.mono (Rel := Eq) ((Twin.sample _).same fun u => Twin.each fun i => ?_) ?_
    · rw [h i]
      split_ifs
      · exact (twin_keys _ _ _ _).map fun _ _ e => e ▸ rfl
      · exact (twin_keys _ _ _ _).map fun _ _ e => e ▸ rfl
      · exact .pure rfl
    · rintro t _ rfl u; exact made_release al rd len t u
  · have all : {y | ∃ i ∈ [] ++ List.finRange 16, B.Shows C J chals j v i.val ∧ J.Passes v i.val ∧ y = (v.list, i.val)} =
        {y | ∃ i : Fin 16, B.Shows C J chals j v i ∧ J.Passes v i ∧ y = (v.list, i.val)} := by simp
    let Rel (k : List (Fin 16)) (N' : Mem R) (M' : Notes R) : Prop := Alike (B.sent C j (.release v) J chals) N' M' ∧ Rest (kept M j (.release v) m w) M' ∧
      M'.passed = M.passed ∪ {y | ∃ i ∈ k, B.Shows C J chals j v i.val ∧ J.Passes v i.val ∧ y = (v.list, i.val)}
    refine Twin.mono (Rel := Rel ([] ++ List.finRange 16)) ?_ fun _ _ s x => Rest.sent s.1 s.2.1 (all ▸ s.2.2)
    rw [later]
    refine Twin.foldlM (Rel := Rel) (List.finRange 16) (fun k i N' M' s => ?_) ⟨alike_kept al _ m w, rfl, by simp [kept]⟩
    have r := s.2.1
    rw [h i]
    by_cases c : B.Shows C J chals j v i.val ∧ J.Passes v i.val
    · rw [if_pos c, if_pos c.1, if_pos c.2]
      refine (twin_unlock s.1 (M := M') ⟨by rw [r]; exact rd.1, by rw [r]; exact rd.2⟩ (c.1.1.2.trans_le len)).mono fun _ M₂ q => ⟨q.1, ?_, ?_⟩
      · have := q.2.1; rw [Rest] at this r ⊢; rw [this, r]
      · rw [q.2.2, s.2.2]
        ext y
        simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_setOf_eq, List.mem_append, List.mem_singleton]
        constructor
        · rintro (e | e | ⟨i', a, b⟩)
          exacts [.inr ⟨i, .inr rfl, c.1, c.2, e⟩, .inl e, .inr ⟨i', .inl a, b⟩]
        · rintro (e | ⟨i', a | rfl, b⟩)
          exacts [.inr (.inl e), .inr (.inr ⟨i', a, b⟩), .inl b.2.2]
    · have n : (if B.Shows C J chals j v i.val then some (if J.Passes v i.val then some (J.resp i (chals.getD i 0)) else none) else none).join = none := by
        split_ifs with a b
        exacts [(c ⟨a, b⟩).elim, rfl, rfl]
      rw [if_neg c, n]
      refine .pure ⟨s.1, r, s.2.2.trans (congrArg _ (Set.ext fun y => ⟨fun ⟨i', a, b⟩ => ⟨i', List.mem_append_left _ a, b⟩, fun ⟨i', a, b⟩ => ⟨i', ?_, b⟩⟩))⟩
      refine (List.mem_append.1 a).resolve_right fun e => c ?_
      rw [← List.mem_singleton.1 e]; exact ⟨b.1, b.2.1⟩
/-- The test of a keeper. -/
theorem twin_test (al : Alike B N M) (v : View p) (π : Proof R) : Twin C C' Eq (recalled C j v π B N)
    ((M.opened (numbered v)).elim (pure False) fun y =>
      (· ∧ ∀ l ∈ (v.list.signers \ C).erase j, π.at j (y j) (R.long.pts.x l) = y l) <$> π.holds C v j (y j)) := by
  rw [recalled, al.opened]
  cases N.opened (numbered v) with
  | none => exact .pure rfl
  | some y => exact Twin.map (Rel := Eq) (up_holds (C := C) π v j (y j) ▸ Twin.ops _) fun _ _ e => e ▸ rfl
/-- A call of Hash. -/
theorem twin_hash (al : Alike B N M) (z : Hash R) : Twin C C' Eq ((N.set z).elim (op (.hash z)) pure) ((M.set z).elim (look (.hash z)) pure) := by
  rw [al.set]
  cases N.set z with
  | none => exact Twin.hash z
  | some y => exact .pure rfl
/-- A showing. -/
theorem twin_show (ok : Prop) (v : View p) (i : ℕ) (k : R.K) :
    Twin C C' (fun (t : Prop) (k' : R.K) => t ↔ k = k') (op (.probe ok (.key ⟨.lock, v, i, j⟩ k))) (look (.key .lock v i j)) := by
  intro g Q ν key S T T' u s
  rw [low_op, above_look]
  simp only [first, Probe.check, keyCell, lawWith_map, cell, lawWith_call, PMF.map_comp]
  exact Coupled.map ((read_same (.key .lock v i j) s).mono (fun _ _ r => ⟨by simp only [comp_apply, r.1], r.2, rfl⟩) le_rfl le_rfl)

end LargeTables.Wire.Ends.Relay
