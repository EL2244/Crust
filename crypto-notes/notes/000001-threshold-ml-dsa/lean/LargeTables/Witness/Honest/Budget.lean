import LargeTables.Witness.Honest.Plan
import LargeTables.Statement.Programs.Ends
import Common.Tools.Calls

/-! # The calls of the honest coordinator, and the messages that it lists -/
noncomputable section
namespace LargeTables.Witness.Honest
open Common Common.KeyOnly Common.Prog Finset Function Classical SeedEngine LargeTables.Setting LargeTables.Run Frame
open LargeTables.Wire.Clerk (clerk Tally play opens)

section Loops
variable {Q α β : Type} {R : Q → Type} {o : Q → Bool} {a : ℕ}
theorem calls_foldlM {f : β → α → Prog Q R β} (hf : ∀ b x, (f b x).Calls o a) (l : List α) (b : β) : (l.foldlM f b).Calls o (l.length * a) := by
  induction l generalizing b with
  | nil => trivial
  | cons x l ih => rw [List.foldlM_cons]; exact (hf b x).bind_le ih (by simp [Nat.succ_mul, add_comm])
theorem calls_mapM {f : α → Prog Q R β} (hf : ∀ x, (f x).Calls o a) (l : List α) : (l.mapM f).Calls o (l.length * a) := by
  induction l with
  | nil => trivial
  | cons x l ih => rw [List.mapM_cons]; exact (hf x).bind_le (fun _ => ih.bind_le (fun _ => Calls.pure _ 0) le_rfl) (by simp [Nat.succ_mul, add_comm])
theorem calls_forM {f : α → Prog Q R Unit} (hf : ∀ x, (f x).Calls o a) (l : List α) : (l.forM f).Calls o (l.length * a) := by
  induction l with
  | nil => trivial
  | cons x l ih => exact (hf x).bind_le (fun _ => ih) (by simp [Nat.succ_mul, add_comm])
theorem few_of_calls {f : (c : Q) → R c → Option β} {m n : ℕ} {x : Prog Q R α} (h : x.Calls (fun _ => true) n) {S : Finset β} (l : #S + n ≤ m) :
    SeedEngine.Setting.Few f m x S := by
  induction x generalizing S n with
  | ret _ => exact le_trans (Nat.le_add_right ..) l
  | draw _ k ih => exact fun b => ih b (h b) l
  | ask c k ih =>
    refine fun r => ih r (h.2 r) ?_
    have a := card_union_le S (f c r).toFinset
    have b : #(f c r).toFinset ≤ 1 := by cases f c r <;> simp
    have c : 1 ≤ n := h.1
    simp only [Bool.toNat_true]
    convert le_trans (Nat.add_le_add_right a (n - 1)) (by omega : _ ≤ m)
end Loops

variable {p : Profile} (hN : p.N ≤ 256) {ok : Bytes → Prop} {u : ℕ}
include hN
theorem short_list (S : Finset p.Party) : S.toList.length * u ≤ 256 * u :=
  Nat.mul_le_mul_right _ ((length_toList S).trans_le ((card_le_univ S).trans ((Fintype.card_fin _).trans_le hN)))
theorem calls_every {Q β : Type} {R : Q → Type} [Inhabited β] {o : Q → Bool} {f : p.Party → Prog Q R β} (hf : ∀ j, (f j).Calls o u) : Prog.Calls o (every f) (256 * u) :=
  (calls_foldlM (fun _ j => (hf j).map) _ _).mono (short_list hN _)

/-! ## Over the ideal steps, and on messages -/
omit hN in
variable (ok) in
/-- A request for List names a message that meets ok. -/
def Lists : Bytes ⊕ Call p → Prop | .inr (.list _ l) => ok l.msg | _ => True
theorem calls_serve {o : Bytes ⊕ Call p → Bool} (h : ∀ x, Lists ok x → (o x).toNat ≤ u) (k sums) {l : Listing p} (hl : ok l.msg) :
    Prog.Calls o (serveList ∅ k sums l [1]) (1064 * u) := by
  have one (x : Call p) (hx : Lists ok (.inr x)) : Prog.Calls o (LargeTables.ask x) u := (Calls.call _).mono (h _ hx)
  have hash (z) : Prog.Calls o (LargeTables.hashed (p := p) z) u := (Calls.call _).mono (h _ trivial)
  have s := short_list hN (u := u) (l.signers \ ∅)
  refine Calls.bind_le ((calls_mapM (fun j => one (.list j l) hl) _).mono s) (b := 808 * u) (fun _ => ?_) (by omega)
  refine Calls.bind_le ((calls_mapM (fun j => one (.number j _ _) trivial) _).mono s) (b := 552 * u) (fun _ => ?_) (by omega)
  refine Calls.bind_le (a := 257 * u) (b := 295 * u) ?_ (fun r => ?_) (by omega)
  · refine Calls.bind_le ((calls_forM (fun j => (one (.release j _ _ _) trivial).bind_le (fun _ => Calls.pure _ 0) (Nat.add_zero u).le) _).mono s) (b := u) (fun _ => ?_) (by omega)
    refine Calls.bind_le (a := u) (b := 0) ((one (.ask _) trivial).bind_le (b := 0) (fun r => ?_) le_rfl) (fun r => ?_) le_rfl <;> split <;> trivial
  split
  swap; · trivial
  refine Calls.bind_le ((calls_forM (fun j => one (.reclaim j _ _) trivial) _).mono s) (b := 39 * u) (fun _ => ?_) (by omega)
  split
  swap; · trivial
  refine (one (.plus ..) trivial).bind_le (b := 38 * u) (fun _ => (Calls.digest hash ..).bind_le (b := 36 * u) (fun _ => ?_) (by omega)) (by omega)
  refine (Calls.each fun _ => Calls.challengeOf hash ..).bind_le (b := 4 * u) (fun _ => ?_) (by omega)
  split
  swap; · trivial
  exact (Calls.accepts hash ..).bind_le (fun _ => Calls.pure _ 0) le_rfl
section
variable {R : Wire.Rings p}
omit hN in
variable (ok) in
def ListsOn : Bytes ⊕ Wire.Turn R → Prop | .inr (.move (.late (.list _ l))) => ok l.msg | _ => True
theorem calls_clerk {o : Bytes ⊕ Wire.Turn R → Bool} (h : ∀ x, ListsOn ok x → (o x).toNat ≤ u) (named e) {x : Bytes ⊕ Call p} (hx : Lists ok x) (T : Tally R) :
    Prog.Calls o (clerk ∅ named e x T) (512 * u) := by
  have one (x : Wire.Turn R) (hx : ListsOn ok (.inr x)) : Prog.Calls o (play x) u := (Calls.call _).mono (h _ hx)
  have up {α : Type} {y : Wire.Player R α} (c : Prog.Calls o y u) : Prog.Calls o y (512 * u) := c.mono (by omega)
  have all {α : Type} {f : Fin p.N → Wire.Player R α} (c : ∀ j, Prog.Calls o (f j) u) : Prog.Calls o (each p.N f) (256 * u) := (Calls.each c).mono (Nat.mul_le_mul_right _ hN)
  rcases x with z | x
  · exact up ((Calls.call _).mono (h (.inl z) trivial)).map
  cases x <;> simp only [clerk]
  case key => exact (one .key trivial).bind_le (b := u) (fun _ => (one (.share _) trivial).bind_le (fun _ => Calls.pure _ 0) le_rfl) (by omega)
  case commit => exact Calls.bind_le ((calls_mapM (fun j => (one (.move (.commit j _)) trivial).map) _).mono (short_list hN _)) (fun _ => Calls.pure _ 0) (by omega)
  case list => exact up ((one (.move (.late (.list ..))) hx).bind_le (fun _ => Calls.pure _ 0) le_rfl)
  case number =>
    refine (one (.move (.late (.number ..))) trivial).bind_le (b := 256 * u) (fun r => ?_) (by omega)
    split
    · exact Calls.ite (Calls.map ((all fun _ => Calls.ite (one (.move (.hash _)) trivial).map (Calls.pure ..)).bind_le (fun _ => Calls.pure _ 0) le_rfl)) (Calls.pure ..)
    · trivial
  case release => exact up ((one (.move (.release ..)) trivial).bind_le (fun _ => Calls.pure _ 0) le_rfl)
  case ask n =>
    cases T.released n (T.asked n)
    · trivial
    refine Calls.bind_le (a := 512 * u) (b := 0) ?_ (fun _ => Calls.pure ..) le_rfl
    refine Calls.bind_le (a := 256 * u) (b := 256 * u) (m := 512 * u) (all fun _ => Calls.ite (one (.move (.hash _)) trivial) (Calls.pure ..)) (fun _ => ?_) (by omega)
    refine Calls.bind_le (a := 256 * u) (all fun j => ?_) (fun _ => Calls.pure _ 0) le_rfl
    exact one (.move (.hash _)) trivial
  all_goals exact up (Calls.map (one _ trivial))
theorem calls_served {α : Type} {o : Bytes ⊕ Wire.Turn R → Bool} (h : ∀ x, ListsOn ok x → (o x).toNat ≤ u) (named e) {m : Adversary p α} {n : ℕ}
    (hm : ∀ (o : Bytes ⊕ Call p → Bool) u, (∀ x, Lists ok x → (o x).toNat ≤ u) → Prog.Calls o m (n * u)) (T : Tally R) : Prog.Calls o (m.serve (clerk ∅ named e) T) (512 * n * u) := by
  refine (Calls.serve_two (o := fun x => decide (¬ Lists ok x)) (k := 512 * 1) (k' := 512 * u) (fun x T => ?_) (hm _ 0 fun x hx => by simp [hx])
    (hm _ 1 fun _ _ => Bool.toNat_le _) T).mono (le_of_eq (by ring))
  split_ifs with c
  · exact calls_clerk hN (ok := fun _ => True) (fun _ _ => Bool.toNat_le _) named e (by rcases x with _ | x; trivial; cases x <;> trivial) T
  · exact calls_clerk hN h named e (by simpa using c) T
theorem calls_closing {o : Bytes ⊕ Wire.Turn R → Bool} (h : ∀ x, ListsOn ok x → (o x).toNat ≤ u) (r S k) {msg : Bytes} (hm : ok msg) (a κ) :
    Prog.Calls o (closing R r S k msg a κ) (676352 * u) := by
  refine (calls_served hN h _ _ (n := 257) (fun o u h => ?_) _).bind_le (b := 512 * 1064 * u)
    (fun _ => (calls_served hN h _ _ (fun o u h => calls_serve hN h _ _ hm) _).map) (by omega)
  have one (x : Call p) (hx : Lists ok (.inr x)) : Prog.Calls o (LargeTables.ask x) u := (Calls.call _).mono (h _ hx)
  refine (one (.commit ..) trivial).bind_le (b := 256 * u) (fun _ => ?_) (by omega)
  exact Calls.bind_le ((calls_forM (fun j => (one (.take j _ _) trivial).bind_le (fun _ => Calls.pure _ 0) (Nat.add_zero u).le) _).mono (short_list hN _)) (fun _ => Calls.pure _ 0) le_rfl
end

/-! ## On the engine -/
variable {F : Frame p} {X : F.Rules} {C' : Finset p.Party} {fix} (rounds : ∀ o P, X.program o = some P → P.depth + P.height ≤ 300)
omit hN in
variable (ok) in
def ListsIn {Z : Type} : Bytes ⊕ F.Turn Z → Prop | .inr (.move (.late (.list _ l))) => ok l.msg | _ => True
theorem calls_rounds (P : F.setting.Program) (B c n i m g) : (mailRounds P B c n i m g).Calls (fun _ => true) (i * 257) := by
  induction i generalizing m g with
  | zero => trivial
  | succ i ih =>
    refine Calls.bind_le (a := 1) (b := 256 * 1 + i * 257) ?_ (fun _ => (calls_every hN fun j => Calls.call_one (Mail.reply j n _)).bind fun _ => ih ..) (by omega)
    generalize Option.bind _ _ = pub
    cases pub
    exacts [trivial, (Calls.call_one _).map]
variable {o : Bytes ⊕ F.Turn F.Mail → Bool} (h : ∀ x, ListsIn ok x → (o x).toNat ≤ u)
include h
omit hN in
theorem calls_turned (x : F.Turn F.Mail) (hx : ListsIn ok (.inr x)) : Prog.Calls o (turned F.setting.Sent (fun z => Call.Ans _ z.call) x) u := (Calls.call _).mono (h _ hx)
include rounds
theorem calls_batch (a n) : Prog.Calls o (batchOn (mailClerk X C' fix) a n) (79153 * u) := by
  refine (calls_every hN fun j => calls_turned h (.draw j) trivial).bind_le (b := 78897 * u) (fun _ => ?_) (by omega)
  refine (calls_every hN fun j => calls_turned h (.start j _) trivial).bind_le (b := 78641 * u) (fun _ => ?_) (by omega)
  refine Calls.bind_le (a := u * 78385) (b := 256 * u) (Calls.via (o := fun _ => true) (fun z => (calls_turned h (.engine z) trivial).mono (by simp)) ?_)
    (fun _ => (calls_every hN fun j => calls_turned h (.collect j _) trivial).bind_le (fun _ => Calls.pure _ 0) le_rfl) (by omega)
  simp only [mailClerk]
  cases e : X.program a
  · trivial
  · exact (calls_rounds hN ..).mono (by have := rounds _ _ e; omega)
/-- The whole run makes under a million calls, and lists its own message only. -/
theorem calls_sign (dealer r S) {msg : Bytes} (hm : ok msg) (a) : Prog.Calls o (signWith (mailClerk X C' fix) dealer r S msg a) (995000 * u) := by
  have list (m) : Prog.Calls o (listOn (F := F) F.setting.Sent (fun z : F.Mail => Call.Ans _ z.call) m) (256 * u) := calls_every hN fun j => calls_turned h (.take j _ _) trivial
  have batch (a n) := calls_batch hN (C' := C') (fix := fix) rounds h a n
  refine Calls.bind_le (a := u * 1) (b := 994990 * u) (Calls.via (o := fun _ => true) (fun z => (calls_turned h (.engine z) trivial).mono (by simp)) (Calls.call_one _))
    (fun _ => ?_) (by omega)
  have rest (y : Option F.Dg × Public × ℕ) : Prog.Calls o ((y.2.1, ·) <$> (do
      let (g, _) ← batchOn (mailClerk X C' fix) (.attempts y.1 (a.val + 2)) (y.2.2 + 1); let (g', _) ← batchOn (mailClerk X C' fix) (.kits y.1 (a.val + 2)) (y.2.2 + 2)
      (closing F.rings r S y.2.1 msg (F.name g a) (F.name g' a)).via (movedOn _ _))) (834658 * u) := by
    refine Calls.map ((batch ..).bind_le (b := 755505 * u) (fun _ => (batch ..).bind_le (b := 1 * (676352 * u)) (fun _ => ?_) (by omega)) (by omega))
    refine Calls.via (o := fun | .inl z => o (.inl z) | .inr (.move x) => o (.inr (.move x)) | _ => false) ?_ (calls_closing hN (ok := ok) ?_ _ _ _ hm ..)
    · rintro (z | _ | _ | _ | _ | x) <;> first | trivial | exact (Calls.call _).mono (by simp)
    · rintro (z | _ | _ | _ | _ | x) hx <;> first | exact Nat.zero_le _ | refine h _ ?_
      · trivial
      · rcases x with _ | _ | _ | _ | x <;> try trivial
        cases x <;> first | exact hx | trivial
  cases dealer
  · refine Calls.bind_le (a := 159331 * u) (Calls.map ?_) rest (by omega)
    refine (batch ..).bind_le (b := 80178 * u) (fun _ => (list _).bind_le (b := 79922 * u) (fun _ => (batch ..).bind_le (b := 769 * u) (fun _ => ?_) (by omega)) (by omega)) (by omega)
    refine (list _).bind_le (b := 513 * u) (fun _ => (calls_turned h .matrix trivial).bind_le (b := 512 * u) (fun _ => ?_) (by omega)) (by omega)
    exact (list _).bind_le (b := 256 * u) (fun _ => (list _).bind_le (fun _ => Calls.pure _ 0) le_rfl) (by omega)
  · exact (calls_turned h .key trivial).bind_le (b := 834659 * u) (fun k => (calls_turned h (.share ..) trivial).bind_le (fun _ => rest (none, k.getD default, 0)) (by omega)) (by omega)

end LargeTables.Witness.Honest
