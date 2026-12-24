import Model.S2.BoxD
namespace E2E.S2.Bx.Mw
open MM Fields Classical Skel Skel.Dist Skel.Q E2E E2E.RO E2E.SB E2E.S2
set_option linter.unusedSectionVars false
attribute [local irreducible] unifT
variable {K : Kem1} {cd : Codec} {nk cm : Nat}

abbrev Out (K : Kem1) := KP K (BA K × ISt K)
def Bn (nk cm : Nat) (W : ISt K → Rat) (T : Out K) (B : Rat) : Prop := ∀ k, IV nk cm T k (fun y => W y.1.2) ≤ B
structure Mv (s s' : ISt K) : Prop where
  priv : ∀ y, look s'.priv y = none → look s.priv y = none
  ro : ∀ z, look s'.ro z = none → look s.ro z = none
  op : s'.opened = s.opened ∨ ∃ n v, n.opens = none ∧ s'.opened = (n, v) :: s.opened
structure Pot (pp : Prop) (nk cm : Nat) (W : ISt K → Rat) : Prop where
  nn : ∀ s, 0 ≤ W s
  mono : ∀ s s', Mv s s' → W s' ≤ W s
  rev : ∀ {β : Type} (d : Dist β) (L : β → List (KN K × Bytes)) (s : ISt K) (st : β → ISt K) (n : Nat), (∀ b, (L b).length = n) →
    (pp → ∀ v, d.E (fun b => Skel.lsum (L b) fun e => I (e.2 = v)) ≤ n * w384) →
    (∀ b, Mv s (st b) ∧ (st b).opened = s.opened ∧ (st b).ro = s.ro) → ∀ f : β → ISt K → Out K,
    (∀ b o, Bn nk cm W (f b { st b with opened := o }) (W { st b with opened := o })) →
    Bn nk cm W (.coin d fun b => ISt.reveal (L b) (st b) (f b)) (W s)

theorem none_cons {X Z : Type} [DecidableEq X] {τ : Table X Z} {x y : X} {z : Z} (h : look ((x, z) :: τ) y = none) : look τ y = none := by
  rw [SB.look_cons] at h; split at h
  · cases h
  · exact h
theorem Mv.of {s s' : ISt K} (a : s'.priv = s.priv := by rfl) (b : s'.ro = s.ro := by rfl) (c : s'.opened = s.opened := by rfl) : Mv s s' :=
  ⟨fun _ h => a ▸ h, fun _ h => b ▸ h, .inl c⟩
variable {W : ISt K → Rat} {B B' : Rat}
theorem Bn.mono {T : Out K} (h : Bn nk cm W T B) (e : B ≤ B') : Bn nk cm W T B' := fun k => Rat.le_trans (h k) e
theorem Bn.ret {a : BA K} {s : ISt K} (h : W s ≤ B) : Bn nk cm W (.ret (a, s)) B := fun k => by rw [IV_ret]; exact h
theorem Bn.fail (h : 0 ≤ B) : Bn nk cm W Prog.fail B := fun k => by rw [IV_fail]; exact h
theorem Bn.coin {β : Type} {d : Dist β} {f : β → Out K} (h0 : 0 ≤ B) (h : ∀ b, d.Supp b → Bn nk cm W (f b) B) : Bn nk cm W (.coin d f) B :=
  fun k => by rw [IV_coin]; exact E_le_const _ h0 fun b hb => h b hb k
theorem Bn.ask {q} {f : _ → Out K} (h0 : 0 ≤ B) (h : ∀ a, Bn nk cm W (f a) B) : Bn nk cm W (.ask q f) B := fun k => by
  unfold IV; simp only [Prog.run, E_bind]; exact E_le_const _ h0 fun r _ => h r.1 r.2
theorem Bn.ite {p : Prop} [Decidable p] {T T' : Out K} (h : p → Bn nk cm W T B) (h' : ¬ p → Bn nk cm W T' B) :
    Bn nk cm W (if p then T else T') B := by
  split
  · exact h ‹_›
  · exact h' ‹_›

def Lk (pp : Prop) (s : ISt K) : Prop := pp → ∀ e ∈ s.link, e.2.2.length = 64
def Ct (pp : Prop) (nk cm : Nat) (W : ISt K → Rat) (f : ISt K → Out K) : Prop := ∀ s, Lk pp s → Bn nk cm W (f s) (W s)
def Ct2 (pp : Prop) (nk cm : Nat) (W : ISt K → Rat) {X : Type} (f : ISt K → X → Out K) : Prop := ∀ s x, Lk pp s → Bn nk cm W (f s x) (W s)

theorem xor_point {d : Bytes} (hd : d.length = 64) (v : Bytes) : P (unifT Y) (fun y => xorB (bytesOf y) d = v) ≤ w384 := by
  by_cases h : ∃ y0 : Y, xorB (bytesOf y0) d = v
  · obtain ⟨y0, rfl⟩ := h
    refine Rat.le_trans (P_mono _ (q := fun y => bytesOf y = bytesOf y0) fun y e =>
      xorB_cancel (by rw [bytesOf_length, hd]) (by rw [bytesOf_length, hd]) e) (Rat.le_trans (bytes_point 64 _) ?_)
    rw [w64]; exact w512_le
  · rw [P_false _ fun y e => h ⟨y, e⟩]; exact w384_nn
theorem y_point (v : Bytes) : P (unifT Y) (fun y => bytesOf y = v) ≤ w384 :=
  Rat.le_trans (bytes_point 64 v) (by rw [w64]; exact w512_le)

theorem Bn.out {T : Out K} (h : Bn nk cm W T B) (k) : IV nk cm T k (fun y => W y.1.2) ≤ B := h k
attribute [local irreducible] Bn lazy
section
variable {pp : Prop} (H : Pot pp nk cm W)
include H
theorem step {s s' : ISt K} {T : Out K} (h : Bn nk cm W T (W s')) (m : Mv s s') : Bn nk cm W T (W s) := h.mono (H.mono _ _ m)
theorem under {f : ISt K → Big → Out K} (hf : Ct2 pp nk cm W f) (n c) (s : ISt K) (l : Lk pp s) : Bn nk cm W (s.under n c f) (W s) := by
  unfold ISt.under
  refine .coin (H.nn _) fun r hr => step H (hf { s with priv := r.2 } r.1 l) ⟨fun y h => ?_, fun _ h => h, .inl rfl⟩
  rcases lazy_cases hr with e | e <;> (have h' : look r.2 y = none := h; rw [e] at h')
  · exact h'
  · exact none_cons h'
theorem call {f : ISt K → Big → Out K} (hf : Ct2 pp nk cm W f) (c) (s : ISt K) (l : Lk pp s) : Bn nk cm W (s.call c f) (W s) := by
  unfold ISt.call
  split
  · exact under H hf _ _ s l
  · exact hf _ _ l
  · exact .coin (H.nn _) fun b _ => .ite (fun _ => .fail (H.nn _)) fun _ =>
      step H (hf _ b l) ⟨fun _ h => h, fun _ h => none_cons h, .inl rfl⟩
  · exact .coin (H.nn _) fun b _ => .ite (fun _ => .fail (H.nn _)) fun _ =>
      step H (hf _ b l) ⟨fun _ h => h, fun _ h => none_cons h, .inl rfl⟩
  · exact .coin (H.nn _) fun b _ => step H (hf _ b l) ⟨fun _ h => h, fun _ h => none_cons h, .inl rfl⟩
attribute [local irreducible] ISt.call ISt.under
theorem half {f : ISt K → KN K → Out K} (hf : Ct2 pp nk cm W f) (n c) (s : ISt K) (l : Lk pp s) : Bn nk cm W (s.half n c f) (W s) := by
  unfold ISt.half
  split
  · refine call H ?_ _ s l
    exact fun s _ l => hf s _ l
  · exact hf _ _ l
theorem expose {f : ISt K → Out K} (hf : Ct pp nk cm W f) (n) (s : ISt K) (l : Lk pp s) : Bn nk cm W (s.expose n f) (W s) := by
  unfold ISt.expose
  refine .ite (fun _ => hf s l) fun _ => ?_
  refine H.rev (unifT Y) _ s (fun _ => s) ((s.link.filter (·.2.1 = (s.root n).1)).length + 1) (fun y => by simp) (fun hp v => ?_)
    (fun _ => ⟨.of, rfl, rfl⟩) (fun _ => f) fun _ o => hf _ l
  simp only [Skel.lsum_cons, Skel.lsum_map]
  rw [E_add, E_lsum, Rat.natCast_add, Rat.add_mul, ← Skel.lsum_const, Rat.add_comm]
  refine add_le' (Skel.lsum_le fun e he => xor_point (l hp e (List.mem_filter.1 he).1) v) ?_
  have e1 : ((1 : Nat) : Rat) = 1 := rfl
  rw [e1, Rat.one_mul]; exact y_point v
attribute [local irreducible] ISt.expose ISt.half
theorem exposeAll {f : ISt K → Out K} (hf : Ct pp nk cm W f) (L : List (KN K)) : ∀ s : ISt K, Lk pp s → Bn nk cm W (ISt.exposeAll L s f) (W s) := by
  induction L with
  | nil => exact hf
  | cons n L ih => intro s l; unfold ISt.exposeAll; exact expose H ih n s l
omit H in
theorem root_len {s : ISt K} (l : Lk pp s) (hp : pp) (a : KN K) : (s.root a).2.length = 64 := by
  unfold ISt.root
  cases e : look s.link a with
  | none => exact zeros_isB.1
  | some x => exact l hp _ (look_mem e)
theorem tie {f : ISt K → Bytes → Out K} (hf : Ct2 pp nk cm W f) (a b) (s : ISt K) (l : Lk pp s) : Bn nk cm W (s.tie a b f) (W s) := by
  unfold ISt.tie
  refine .ite (fun _ => hf s _ l) fun _ => .ite (fun _ => .coin (H.nn _) fun d _ => step H (hf _ _ fun hp e he => ?_) .of) fun _ => ?_
  · rcases List.mem_cons.1 he with rfl | he
    · show (xorB _ _).length = 64
      rw [xorB_length, root_len l hp, bytesOf_length]; rfl
    · exact l hp e he
  · refine expose H (fun s l => ?_) a s l
    refine expose H ?_ b s l
    exact fun s l => hf s _ l
attribute [local irreducible] ISt.tie
theorem tieAll (L : List (KN K × KN K)) {f : ISt K → List Bytes → Out K} (hf : Ct2 pp nk cm W f) :
    ∀ s : ISt K, Lk pp s → Bn nk cm W (ISt.tieAll L s f) (W s) := by
  induction L generalizing f with
  | nil => exact fun s l => hf s _ l
  | cons x L ih =>
    intro s l; unfold ISt.tieAll
    refine tie H (fun s d l => ?_) _ _ s l
    exact ih (f := fun s r => f s (d :: r)) (fun s _ l => hf s _ l) s l
theorem comps (th i w) (L : List (Id × KN K)) {f : ISt K → List (Id × KN K) → Out K} (hf : Ct2 pp nk cm W f) :
    ∀ s : ISt K, Lk pp s → Bn nk cm W (ISt.comps th i w L s f) (W s) := by
  induction L generalizing f with
  | nil => exact fun s l => hf s _ l
  | cons x L ih =>
    intro s l
    obtain ⟨j, m⟩ := x
    cases m <;> simp only [ISt.comps]
    case val v =>
      refine call H (fun s a l => ?_) _ s l
      exact ih (f := fun s r => f s ((0, .val (a.take 64)) :: r)) (fun s _ l => hf s _ l) s l
    all_goals exact ih (f := fun s r => f s (_ :: r)) (fun s _ l => hf s _ l) s l
attribute [local irreducible] ISt.exposeAll ISt.tieAll ISt.comps
theorem unlock {f : ISt K → Out K} (hf : Ct pp nk cm W f) (n) (s : ISt K) (l : Lk pp s) : Bn nk cm W (s.unlock cd n f) (W s) := by
  unfold ISt.unlock
  split
  · dsimp only
    refine exposeAll H (fun s' l' => ?_) _ s l
    refine .ite (fun _ => .fail (H.nn _)) fun _ => step H (hf _ l') ⟨fun _ h => h, fun z h => ?_, .inr ⟨_, _, rfl, rfl⟩⟩
    have h' : look (_ ++ s'.ro) z = none := h
    rw [look_append] at h'
    exact (Option.or_eq_none_iff.1 h').2
  · exact hf s l
attribute [local irreducible] ISt.unlock
theorem unlockAll {f : ISt K → Out K} (hf : Ct pp nk cm W f) (L : List (KN K)) :
    ∀ s : ISt K, Lk pp s → Bn nk cm W (ISt.unlockAll cd L s f) (W s) := by
  induction L with
  | nil => exact hf
  | cons n L ih => intro s l; unfold ISt.unlockAll; exact unlock H ih n s l
attribute [local irreducible] ISt.unlockAll ISt.reveal
theorem send {f : ISt K → Big → Out K} (hf : Ct2 pp nk cm W f) (n c) (s : ISt K) (l : Lk pp s) : Bn nk cm W (s.send cd n c f) (W s) := by
  unfold ISt.send
  split
  · exact hf _ _ l
  · refine H.rev (unifT Big) _ s (fun x => { s with priv := ((n, c), x) :: s.priv }) (if KN.der n c ∈ s.names then 1 else 0)
      (fun x => by split <;> rfl) (fun _ v => ?_) (fun x => ⟨⟨fun _ h => none_cons h, fun _ h => h, .inl rfl⟩, rfl, rfl⟩)
      (fun x s => ISt.unlockAll cd s.due s fun s => f s x) fun x o => unlockAll H (fun s l => hf s x l) _ _ l
    by_cases m : KN.der n c ∈ s.names
    · simp only [if_pos m, Skel.lsum_cons, Skel.lsum_nil, Rat.add_zero]
      have e1 : ((1 : Nat) : Rat) = 1 := rfl
      rw [e1, Rat.one_mul, ← w48]; exact take_point 64 (by decide) v
    · simp only [if_neg m, Skel.lsum_nil, E_zero]; exact cast_nn _ w384_nn
attribute [local irreducible] ISt.send
theorem sendAll {f : ISt K → Out K} (hf : Ct pp nk cm W f) (L : List (KN K × KCall K)) :
    ∀ s : ISt K, Lk pp s → Bn nk cm W (ISt.sendAll cd L s f) (W s) := by
  induction L with
  | nil => exact hf
  | cons x L ih =>
    intro s l; unfold ISt.sendAll
    refine send H ?_ _ _ s l
    exact fun s _ l => ih s l
attribute [local irreducible] ISt.sendAll
theorem give (s : ISt K) (n) : Bn nk cm W (s.give n) (W s) := .ret (H.mono _ _ .of)
theorem again (s : ISt K) (c) : Bn nk cm W (s.again c) (W s) := .ret (H.mono _ _ .of)

theorem box (q : BQ K) (s : ISt K) (l : Lk pp s) : Bn nk cm W (boxI cd true s q) (W s) := by
  have z := H.nn s
  cases q with
  | hash x => simp only [boxI]; exact .coin z fun r _ => .ret (H.mono _ _ .of)
  | ro c => simp only [boxI]; refine call H ?_ c s l; exact fun _ _ _ => .ret Rat.le_refl
  | ek p => simp only [boxI]; exact .ask z fun a => by cases a <;> first | exact .ret Rat.le_refl | exact .fail z
  | mention y => simp only [boxI]; exact .ret (H.mono _ _ .of)
  | hedge p => simp only [boxI]; exact give H s _
  | sum sk b => simp only [boxI]; exact .ret Rat.le_refl
  | tell a => simp only [boxI]; exact .ret Rat.le_refl
  | derive h c =>
    simp only [boxI]; split
    · refine call H ?_ _ s l; exact fun s _ _ => give H s _
    · exact give H s _
    · split <;> exact give H s _
    · exact give H s _
  | enc sv tk i j p =>
    simp only [boxI]; split
    · exact again H s _
    · refine .ask z fun a => ?_
      cases a <;> first | exact .fail z | exact .ite (fun _ => .fail z) fun _ => step H (again H _ _) .of
  | encTo sv tk i j e =>
    simp only [boxI]; split
    · exact again H s _
    · exact .coin z fun r _ => step H (again H _ _) .of
  | dec p ct =>
    simp only [boxI]
    refine .ask z fun a => ?_
    split <;> first | exact .fail z | exact step H (give H _ _) .of
  | pair a b i j cx lo hi =>
    simp only [boxI]
    refine half H (fun s u l => ?_) _ _ s l
    refine half H (fun s v _ => ?_) _ _ s l
    split <;> exact give H s _
  | eval h c =>
    simp only [boxI]; split
    · refine call H ?_ _ s l; exact fun _ _ _ => .ret Rat.le_refl
    · refine send H ?_ _ _ s l; exact fun _ _ _ => .ret Rat.le_refl
    · split
      · exact .ret Rat.le_refl
      · exact .coin z fun x _ => .ite (fun _ => .fail z) fun _ => .ret (H.mono _ _ ⟨fun _ h => none_cons h, fun _ h => h, .inl rfl⟩)
    · refine under H ?_ _ _ s l; exact fun _ _ _ => .ret Rat.le_refl
  | check h c n tag =>
    simp only [boxI]; split
    · refine call H ?_ _ s l; exact fun _ _ _ => .ret Rat.le_refl
    · exact .ret Rat.le_refl
  | vkey th i w L =>
    simp only [boxI]
    refine comps H th i w _ (fun s r l => ?_) s l
    have op : ∀ (s : ISt K) v, Bn nk cm W (ISt.give { s with opened := (.vk th i w (r.map (·.1)) (r.map (·.2)), v) :: s.opened }
        (.vk th i w (r.map (·.1)) (r.map (·.2)))) (W s) := fun s v =>
      step H (give H _ _) ⟨fun _ h => h, fun _ h => h, .inr ⟨_, _, rfl, rfl⟩⟩
    refine .ite (fun _ => op s _) fun _ => .ite (fun _ => give H s _) fun _ => ?_
    refine sendAll H ?_ _ s l
    exact fun s _ => op s _
  | «seal» sk th i w m hs =>
    simp only [boxI]; split
    · refine exposeAll H (fun s l => ?_) _ s l
      refine call H ?_ _ s l
      exact fun s _ _ => .ret Rat.le_refl
    · exact .ret Rat.le_refl
    · exact .coin z fun _ _ => .ret (H.mono _ _ .of)
    · refine .ite (fun _ => ?_) fun _ => ?_
      · refine tieAll H _ ?_ s l
        exact fun s _ _ => .ret (H.mono _ _ .of)
      · refine exposeAll H ?_ _ s l
        exact fun s _ => .ret (H.mono _ _ .of)
theorem istep_le {s : ISt K} (l : Lk pp s) (k : SB.KS K) (q : BQ K) : (istep cd nk cm (s, k) q).E (fun y => W y.2.1) ≤ W s := by
  rw [I_def]; exact (box H q s l).out k
end

end E2E.S2.Bx.Mw
