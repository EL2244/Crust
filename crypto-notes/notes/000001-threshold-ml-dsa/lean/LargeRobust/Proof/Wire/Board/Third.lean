import LargeRobust.Proof.Wire.Board.Sums

/-! # A board that reads keys and votes only when they have shown -/
noncomputable section
namespace LargeRobust.Wire.Board
open Common Common.KeyOnly SeedEngine Finset Function Classical
open scoped ENNReal
open MoulinTables (Name)
open LargeTables (Profile Listing)
variable {p : Profile} {W : Wires p} [Fintype W.E] {R : Rings W} (C C' : Finset p.Party) {α β : Type}

variable (W) in
/-- Blinds as drawn, with the view and the factor under which they took up keys, and refusal blinds. -/
structure Sup where (lam : Name → Option ((Fin p.T → W.E) × Option (View W × W.E)) := fun _ => none) (ref : Name → Option W.E := fun _ => none)
inductive Mode | idle | shut | shown
def trueLam (y : (Fin p.T → W.E) × Option (View W × W.E)) : OnCells R (Fin p.T → W.E) := y.2.elim (pure y.1) fun u =>
  (fun k => y.1 - lift C u.1 u.2 k) <$> each p.N fun j => (call (R := Table.Val) (.key u.1 j) : OnCells R W.E)
def supply (S : Sup W) (m : Mode) (v : View W) (c : W.E) : OnCells R (Blinds W × Sup W) := do
  let ρ : W.E ← (S.ref v.attempt).elim (sample (unif W.E)) pure
  let S : Sup W := { S with ref := update S.ref v.attempt (some ρ) }
  show OnCells R (Blinds W × Sup W) from match m with
  | .idle => pure ((0, ρ), S)
  | .shut => (fun y => ((y, ρ), { S with lam := update S.lam v.attempt (some (y, some (v, c))) })) <$> sample (unif (Fin p.T → W.E))
  | .shown => (S.lam v.attempt).elim ((fun y => ((y, ρ), { S with lam := update S.lam v.attempt (some (y, none)) })) <$> sample (unif (Fin p.T → W.E)))
      (fun y => (fun l => ((l, ρ), S)) <$> trueLam C y)
def sub (v : View W) (b : Blinds W) (hide : Prop) : (z : Table R) → OnCells R z.Val
  | .blinds _ => pure b | .key u j => if u = v ∧ ¬ hide then call (R := Table.Val) (.key u j) else pure (0 : W.E) | .vote .. => pure (0 : W.E) | z => call z
variable (R) in
def mode (M : Notes W) (v : View W) (x : Values W) (last : Prop) : Mode :=
  if v.toss ≠ none ∧ v.chal ≠ none then if M.pads (main v) v ≠ none then .shown else if last ∧ factor R v x ≠ 0 then .shut else .idle else .idle
def Opening.Big (o : Opening) : Prop := o = .second ∨ o = .fourth
variable (R) in
def thin : (x : Post W) → Rec W → Notes W × Sup W → OnCells R (x.Reply × Notes W × Sup W)
  | .hash z, B, s => (·, s) <$> if Shut R C B z then call (R := Table.Val) (.hash z) else (s.1.set z).elim (call (R := Table.Val) (.hash z)) pure
  | .send N v x j last, B, s => do
    let hide := ¬ (B.after (.send N v x j last) {}).Shown R C v
    let b ← supply C s.2 (mode R s.1 v x last) v (factor R v x)
    (fun r => (r.1, r.2, b.2)) <$> ev (sub v b.1 hide) (sayingBy C C' (fun M v => if hide then pure M else M.reveal C C' v) (knowing s.1 N x) v j last)
  | .key v j k ok, B, s => (·, s) <$> if B.Shown R C v then (fun y : W.E => k = y ∧ ok) <$> call (R := Table.Val) (.key v j) else pure False
  | .vote w j, _, s => onCells ((·, s) <$> voting C w j)
  | .count w j G t _, B, s => (fun y : p.Party → W.E => (({i ∈ G | i ∈ C ∨ i = j ∨ i ∈ B.voted w ∧ t i = y i} : Finset p.Party), s)) <$>
      each p.N fun i => if i ∈ B.voted w then call (R := Table.Val) (.vote w i j) else pure (0 : W.E)
  | .bare o N v x j signer, _, s => do
    let b ← supply C s.2 (if Opening.Big o then .shown else .idle) v 0
    (fun r => (r.1, r.2, b.2)) <$> ev (sub v b.1 ((o.uses v).2 = none)) (showingBy C C' (fun M v => M.reveal C C' v) (signing C' (knowing s.1 N x) v signer) o v j signer)
variable (R) in
def third := logged C (thin R C C')

variable (R) in
/-- The blinds of a took up the keys of u. -/
def Leaky (B : Rec W) (a : Name) (u : View W) : Prop := u.attempt = a ∧ u.toss ≠ none ∧ B.Done C u ∧ (∃ N x, (u, N, x) ∈ B.read ∧ factor R u x ≠ 0) ∧
  ∀ o w, (o, w) ∈ B.opened → Opening.Big o → w.attempt = a → B.Shown R C u
variable (R) in
structure Kept (B : Rec W) (M : Notes W) (S : Sup W) : Prop where
  good : Good C B
  chain : ∀ u, u.poly ≠ none → B.who u ⊆ B.who u.second
  two : ∀ u, (.second, u) ∈ B.opened → u.poly = none ∧ u.toss ≠ none
  four : ∀ u, (.fourth, u) ∈ B.opened → u.poly ≠ none ∧ u.toss ≠ none ∧ B.Done C u.second
  pads : ∀ v, v.chal ≠ none → (M.pads (main v) v ≠ none ↔ ((if v.poly = none then .second else .fourth), v) ∈ B.opened)
  plain : ∀ a l, S.lam a = some (l, none) → ∃ o u, (o, u) ∈ B.opened ∧ Opening.Big o ∧ u.attempt = a
  leak : ∀ a l u c, S.lam a = some (l, some (u, c)) → Leaky R C B a u
  drawn : ∀ o w, (o, w) ∈ B.opened → Opening.Big o → S.lam w.attempt ≠ none

variable {C C'} {B : Rec W} {M : Notes W} {S : Sup W} {v : View W} {N : Names W} {x : Values W} {j : p.Party}
theorem second_self (h : v.poly = none) : v.second = v := by cases v; cases h; rfl
theorem same_list {u : View W} (h : u.second = v.second) : u.list = v.list := (congrArg View.list h :)
theorem Kept.done (h : Kept R C B M S) {u : View W} (d : B.Done C u) : B.Done C u.second := by
  by_cases c : u.poly = none
  · rwa [second_self c]
  · exact ⟨d.1.mono (h.chain u c), d.2.trans (h.chain u c)⟩
theorem grows {y : Post W} (r) : (∀ u, B.who u ⊆ (B.after y r).who u) ∧ B.read ⊆ (B.after y r).read ∧ B.opened ⊆ (B.after y r).opened ∧ ∀ w, B.voted w ⊆ (B.after y r).voted w := by
  cases y with
  | send N v x j last => exact ⟨fun u => by simp only [Rec.after, update_apply]; split_ifs with c; exacts [c ▸ subset_insert .., Subset.rfl], Set.subset_insert .., le_rfl, fun _ => Subset.rfl⟩
  | vote w j => exact ⟨fun _ => Subset.rfl, le_rfl, le_rfl, fun u => by simp only [Rec.after, update_apply]; split_ifs with c; exacts [c ▸ subset_insert .., Subset.rfl]⟩
  | bare => exact ⟨fun _ => Subset.rfl, Set.subset_insert .., Set.subset_insert .., fun _ => Subset.rfl⟩
  | _ => exact ⟨fun _ => Subset.rfl, le_rfl, le_rfl, fun _ => Subset.rfl⟩
theorem done_after {y : Post W} (r) {u} (d : B.Done C u) : (B.after y r).Done C u := ⟨d.1.mono ((grows r).1 u), d.2.trans ((grows r).1 u)⟩
theorem shown_after {y : Post W} (r) {u} (d : B.Shown R C u) : (B.after y r).Shown R C u := by
  rw [shown_iff] at d ⊢
  exact d.imp (fun e => (grows r).2.2.1 e) fun ⟨a, N, x, b, c⟩ => ⟨done_after r a, N, x, (grows r).2.1 b, c⟩
theorem false_coin {u : View W} {N' x'} (pair : Pair (u, N', x') (v, N, x)) (e : u = v.second) (t : u.toss ≠ none) (n : factor R u x' ≠ 0) : ¬ Rec.TrueCoin R v x := fun c => by
  subst e
  refine n ((factor_zero t).2 ?_)
  rw [if_pos (show v.second.poly = none from rfl), Rec.TrueCoin, show x'.coin = x.coin from (pair rfl).2.1]; exact c
theorem leak_view (h : Kept R C B M S) {a l u c} (e : S.lam a = some (l, some (u, c))) (alone : B.Alone C v) (t : v.attempt = a) : u.second = v.second :=
  let k := h.leak a l u c e; alone u (k.1.trans t.symm) k.2.1 (.inl k.2.2.1)
/-- Blinds that take up keys are new. -/
theorem Kept.new (h : Kept R C B M S) {last} (al : B.Allows R C (.send N v x j last)) (m : mode R M v x last = .shut) :
    S.lam v.attempt = none ∧ last ∧ v.toss ≠ none ∧ v.chal ≠ none ∧ factor R v x ≠ 0 ∧ M.pads (main v) v = none ∧ ¬ (B.after (.send N v x j last) {}).Shown R C v := by
  unfold mode at m; split_ifs at m with a b c
  have nd : ¬ B.Done C v := fun d => al.2.2.1 (d.2 al.1)
  have alone := al.2.2.2.2.2.2.2.2.2.1 c.1 a.1
  have live := al.2.2.2.2.2.2.2.2.2.2 c.1
  have shut := mt (h.pads v a.2).2 b
  refine ⟨?_, c.1, a.1, a.2, c.2, not_not.1 b, fun z => ?_⟩
  swap
  · rcases (shown_send h.good al).1 z with z | z
    exacts [(shown_iff.1 z).elim shut fun z => nd z.1, c.2 ((factor_zero a.1).2 z.2.2)]
  rcases e : S.lam v.attempt with _ | ⟨l, _ | ⟨u, c'⟩⟩
  · rfl
  · obtain ⟨o, u, e, rfl | rfl, t⟩ := h.plain _ _ e
    · have := (second_self (h.two u e).1).symm.trans (alone u t (h.two u e).2 (.inr ⟨_, e⟩))
      by_cases d : v.poly = none
      · rw [if_pos d] at shut; exact (shut (second_self d ▸ this ▸ e)).elim
      · exact ((live d).2.2.2.2.1 (this ▸ e)).elim
    · have := alone u t (h.four u e).2.1 (.inr ⟨_, e⟩)
      by_cases d : v.poly = none
      · exact (nd (second_self d ▸ this ▸ (h.four u e).2.2)).elim
      · rw [if_neg d] at shut; exact (shut ((live d).2.2.2.2.2 u (same_list this) (h.four u e).1 (.inr ⟨.fourth, nofun, e⟩) ▸ e)).elim
  · have k := h.leak _ _ _ _ e
    have s := leak_view h e alone rfl
    by_cases d : v.poly = none
    · exact (nd (second_self d ▸ s ▸ h.done k.2.2.1)).elim
    by_cases d' : u.poly = none
    · obtain ⟨N', x', m, n⟩ := k.2.2.2.1
      exact (false_coin (al.2.2.2.2.1 _ m) ((second_self d').symm.trans s) k.2.1 n (live d).2.2.2.1).elim
    · exact (nd ((live d).2.2.2.2.2 u (same_list s) d' (.inl (done_after (y := .send N v x j last) {} k.2.2.1)) ▸ k.2.2.1)).elim
/-- What a supply does to the blinds. -/
def Sup.Next (S : Sup W) (m : Mode) (v : View W) (c : W.E) (S' : Sup W) : Prop := match m with
  | .idle => S'.lam = S.lam | .shut => ∃ y, S'.lam = update S.lam v.attempt (some (y, some (v, c)))
  | .shown => S.lam v.attempt ≠ none ∧ S'.lam = S.lam ∨ S.lam v.attempt = none ∧ ∃ y, S'.lam = update S.lam v.attempt (some (y, none))
theorem Leaky.after {y : Post W} (r) {a u} (h : Leaky R C B a u) (n : ∀ o w, (o, w) ∈ (B.after y r).opened → (o, w) ∉ B.opened → Opening.Big o → w.attempt = a → (B.after y r).Shown R C u) :
    Leaky R C (B.after y r) a u :=
  ⟨h.1, h.2.1, done_after r h.2.2.1, let ⟨N, x, m, c⟩ := h.2.2.2.1; ⟨N, x, (grows r).2.1 m, c⟩, fun o w e b t =>
    if k : (o, w) ∈ B.opened then shown_after r (h.2.2.2.2 o w k b t) else n o w e k b t⟩
theorem Kept.send (h : Kept R C B M S) {last} (al : B.Allows R C (.send N v x j last)) {M' S'} (pads : M'.pads = M.pads)
    (next : S.Next (mode R M v x last) v (factor R v x) S') (r) : Kept R C (B.after (.send N v x j last) r) M' S' := by
  have old {a l u c} (e : S.lam a = some (l, some (u, c))) : Leaky R C (B.after (.send N v x j last) r) a u := (h.leak a l u c e).after r fun _ _ a b => (b a).elim
  have base (lam : S'.lam = S.lam ∨ S.lam v.attempt = none ∧ ∃ y, S'.lam = update S.lam v.attempt (some (y, some (v, factor R v x))) ∧ Leaky R C (B.after (.send N v x j last) r) v.attempt v) :
      Kept R C (B.after (.send N v x j last) r) M' S' := by
    refine ⟨h.good.after al r, fun u c i hi => ?_, h.two, fun u e => ⟨(h.four u e).1, (h.four u e).2.1, done_after r (h.four u e).2.2⟩, pads ▸ h.pads, fun a l e => ?_,
      fun a l u c e => ?_, fun o w e b => ?_⟩
    · refine (grows (y := .send N v x j last) r).1 _ ?_
      simp only [Rec.after, update_apply] at hi; split_ifs at hi with d
      · subst d; exact (mem_insert.1 hi).elim (· ▸ (al.2.2.2.2.2.2.2.1 c).2) fun z => h.chain _ c z
      · exact h.chain u c hi
    · rcases lam with z | ⟨-, y, z, -⟩ <;> rw [z] at e
      · exact h.plain a l e
      · rw [update_apply] at e; split_ifs at e; exacts [(by cases e), h.plain a l e]
    · rcases lam with z | ⟨-, y, z, k⟩ <;> rw [z] at e
      · exact old e
      · rw [update_apply] at e; split_ifs at e with d; exacts [by cases e; exact d ▸ k, old e]
    · rcases lam with z | ⟨-, y, z, -⟩ <;> rw [z]
      · exact h.drawn o w e b
      · rw [update_apply]; split_ifs; exacts [nofun, h.drawn o w e b]
  rcases m : mode R M v x last with _ | _ | _ <;> rw [m] at next
  · exact base (.inl next)
  · obtain ⟨a, b, c, -, d, -⟩ := h.new al m
    obtain ⟨y, e⟩ := next
    refine base (.inr ⟨a, y, e, rfl, c, ?_, ⟨N, x, .inl rfl, d⟩, fun o w z k t => (h.drawn o w z k (t ▸ a)).elim⟩)
    simp only [Rec.Done, Rec.after, update_self, insert_nonempty, true_and, subset_insert_iff]; exact al.2.2.2.1.1 b
  · refine base (.inl (next.resolve_right fun z => ?_).2)
    unfold mode at m; split_ifs at m with a b
    exact h.drawn _ v ((h.pads v a.2).1 b) (by unfold Opening.Big; split_ifs <;> simp) z.1
/-- The keys that blinds took up have shown when the blinds show. -/
theorem Kept.bare_shown (h : Kept R C B M S) {o s} (al : B.Allows R C (.bare o N v x j s)) (big : Opening.Big o) {l u c} (e : S.lam v.attempt = some (l, some (u, c))) (r) :
    (B.after (.bare o N v x j s) r).Shown R C u := by
  have k := h.leak _ _ _ _ e
  have sec := leak_view h e al.2.2.2.2.2.1 rfl
  refine (shown_bare h.good al).2 (.inr ?_)
  rcases big with rfl | rfl
  · have d := al.2.2.2.2.2.2.1
    have d' : u.poly = none := by_contra fun n => (al.2.2.2.2.2.2.2.1 u (same_list sec) n).1 k.2.2.1
    exact ⟨(second_self d').symm.trans (sec.trans (second_self d)), (if_pos d).symm⟩
  · obtain ⟨live, bit⟩ := al.2.2.2.2.2.2
    obtain ⟨N', x', m, n⟩ := k.2.2.2.1
    by_cases d' : u.poly = none
    · exact (false_coin (al.2.2.2.1 _ m) ((second_self d').symm.trans sec) k.2.1 n live.2.2.2.1).elim
    · exact ⟨live.2.2.2.2.2 u (same_list sec) d' (.inl k.2.2.1), (if_neg live.1).symm⟩
theorem Kept.bare (h : Kept R C B M S) {o s} (al : B.Allows R C (.bare o N v x j s)) {M' S'}
    (pads : ∀ u w, M'.pads u w ≠ none ↔ M.pads u w ≠ none ∨ (o.uses v).1 = some (u, w) ∨ (o.uses v).2 = some u ∧ w = v)
    (next : S.Next (if Opening.Big o then .shown else .idle) v 0 S') (r) : Kept R C (B.after (.bare o N v x j s) r) M' S' := by
  have lam : S'.lam = S.lam ∧ (Opening.Big o → S.lam v.attempt ≠ none) ∨ Opening.Big o ∧ ∃ y, S'.lam = update S.lam v.attempt (some (y, none)) := by
    split_ifs at next with b
    exacts [next.imp (fun z => ⟨z.2, fun _ => z.1⟩) fun z => ⟨b, z.2⟩, .inl ⟨next, fun z => (b z).elim⟩]
  have old {a l u c} (e : S.lam a = some (l, some (u, c))) : Leaky R C (B.after (.bare o N v x j s) r) a u := (h.leak a l u c e).after r fun o' w z n b t => by
    cases z.resolve_right n; exact h.bare_shown al b (t ▸ e) r
  refine ⟨h.good.after al r, h.chain, ?_, ?_, fun w c => ?_, fun a l e => ?_, fun a l u c e => ?_, fun o' w e b => ?_⟩
  · rintro u (e | e); exacts [by cases e; exact ⟨al.2.2.2.2.2.2.1, al.2.2.1⟩, h.two u e]
  · rintro u (e | e); exacts [by cases e; exact ⟨al.2.2.2.2.2.2.1.1, al.2.2.1, al.2.2.2.2.2.2.1.2.2.1⟩, h.four u e]
  · rw [pads, h.pads w c]
    simp only [Rec.after, Set.mem_insert_iff, Prod.mk.injEq, or_comm (b := _ ∈ B.opened)]
    refine or_congr_right ?_
    have al := al.2.2.2.2.2.2
    by_cases e : w = v
    · subst e; unfold main; cases o <;> split_ifs with d <;> simp [Opening.uses, c]
    · unfold main; cases o <;> split_ifs <;> simp [Opening.uses, e]
  · rcases lam with ⟨z, -⟩ | ⟨b, y, z⟩ <;> rw [z] at e
    · obtain ⟨o', u, a, b⟩ := h.plain a l e; exact ⟨o', u, .inr a, b⟩
    · rw [update_apply] at e; split_ifs at e with d
      · exact ⟨o, v, .inl rfl, b, d.symm⟩
      · obtain ⟨o', u, a, b⟩ := h.plain a l e; exact ⟨o', u, .inr a, b⟩
  · rcases lam with ⟨z, -⟩ | ⟨b, y, z⟩ <;> rw [z] at e
    · exact old e
    · rw [update_apply] at e; split_ifs at e; exacts [(by cases e), old e]
  · rcases lam with ⟨z, k⟩ | ⟨-, y, z⟩ <;> rw [z]
    · rcases e with e | e; exacts [by cases e; exact k b, h.drawn o' w e b]
    · rw [update_apply]; split_ifs with d
      · nofun
      · exact h.drawn o' w (e.resolve_left fun z => d (by cases z; rfl)) b
theorem Kept.other (h : Kept R C B M S) {y : Post W} (al : B.Allows R C y) (n : Quiet y) (r) : Kept R C (B.after y r) M S := by
  cases y <;> first | exact n.elim | exact ⟨h.good.after al r, h.chain, h.two, h.four, h.pads, h.plain, h.leak, h.drawn⟩
theorem leaves_supply (m v c) : Leaves (fun r => S.Next m v c r.2) (supply (R := R) C S m v c) := by
  refine leaves_then _ fun ρ => ?_
  cases m
  · exact rfl
  · exact fun y => ⟨y, rfl⟩
  · dsimp only
    rcases e : S.lam v.attempt with _ | y
    · exact fun y => .inr ⟨e, y, rfl⟩
    · rw [Option.elim, ← bind_pure_comp]; exact leaves_then _ fun _ => .inl ⟨by simp [e], rfl⟩
theorem leaves_via {Z Z' : Type} {V : Z → Type} {V' : Z' → Type} {P : α → Prop} {q : Prog Z V α} (h : Leaves P q) (s : (z : Z) → Prog Z' V' (V z)) : Leaves P (q.via s) := by
  induction q with
  | ret a => exact h
  | draw l k ih => exact fun b => ih b (h b)
  | ask z k ih => exact leaves_then _ fun r => ih r (h r)
theorem leaves_reveal (M : Notes W) (v) : Leaves (·.pads = M.pads) (M.reveal (R := R) (X := Empty) (Y := fun _ => Unit) C C' v) :=
  leaves_then _ fun _ => leaves_foldlM (fun _ _ i => leaves_then _ fun _ => leaves_then _ fun _ => leaves_then _ fun _ => leaves_then _ fun _ => i) _ rfl
theorem leaves_saying {rv : Rv R} (hr : ∀ M v, Leaves (·.pads = M.pads) (rv M v)) (M : Notes W) (last) : Leaves (fun r => r.2.pads = M.pads) (sayingBy C C' rv M v j last) := by
  have say (M' : Notes W) (e : M'.pads = M.pads) (u) : Leaves (fun r => r.2.pads = M.pads) (M'.say (R := R) (X := Empty) (Y := fun _ => Unit) C C' u v j last) := leaves_then _ fun _ => e
  have rev (M' : Notes W) (e : M'.pads = M.pads) (c : Prop) [Decidable c] : Leaves (·.pads = M.pads) (if c then rv M' v else pure M') := by
    split_ifs; exacts [e ▸ hr M' v, e]
  rw [sayingBy]
  by_cases c₁ : v.toss = none
  · rw [if_pos c₁, ← bind_pure_comp]; exact leaves_seq (say M rfl _) fun _ e => e
  rw [if_neg c₁]
  by_cases c₂ : v.chal = none
  · rw [if_pos c₂]; exact rfl
  rw [if_neg c₂]
  by_cases c₃ : v.poly = none
  · simp only [if_pos c₃, ite_join]
    exact leaves_seq (say M rfl _) fun r e => leaves_seq (rev r.2 e _) fun _ e => leaves_then _ fun _ => leaves_then _ fun _ => e
  · simp only [if_neg c₃, ite_join]
    exact leaves_seq (say M rfl _) fun r e => leaves_seq (say r.2 e _) fun r e => leaves_seq (rev r.2 e _) fun _ e => leaves_then _ fun _ => leaves_then _ fun _ => e
theorem leaves_fix (M : Notes W) (u v) : Leaves (fun M' => ∀ u' w, M'.pads u' w ≠ none ↔ M.pads u' w ≠ none ∨ u' = u ∧ w = v) (M.fix (R := R) (X := Empty) (Y := fun _ => Unit) C C' u v) := by
  unfold Notes.fix; split_ifs with c
  · refine leaves_then _ fun _ => leaves_then _ fun _ u' w => ?_
    by_cases a : u' = u <;> by_cases b : w = v <;> simp [a, b]
  · exact fun u' w => ⟨.inl, fun z => z.elim id fun z => z.1 ▸ z.2 ▸ c⟩
theorem leaves_showing (M : Notes W) (o signer) : Leaves (fun r => ∀ u w, r.2.pads u w ≠ none ↔ M.pads u w ≠ none ∨ (o.uses v).1 = some (u, w) ∨ (o.uses v).2 = some u ∧ w = v)
    (showingBy (R := R) C C' (fun M v => M.reveal C C' v) M o v j signer) := by
  refine leaves_seq (P := fun M' => ∀ u w, M'.pads u w ≠ none ↔ M.pads u w ≠ none ∨ (o.uses v).1 = some (u, w)) ?_ fun M₁ h₁ =>
    leaves_seq (P := fun M' => ∀ u w, M'.pads u w ≠ none ↔ M₁.pads u w ≠ none ∨ (o.uses v).2 = some u ∧ w = v) ?_ fun M₂ h₂ => leaves_then _ fun _ => ?_
  · rcases (o.uses v).1 with _ | ⟨u, w⟩
    · exact fun _ _ => by simp
    · rw [Option.elim, ← bind_pure (Notes.fix ..)]; exact leaves_seq (leaves_fix M u w) fun _ e u' w' => (e u' w').trans (by simp [eq_comm])
  · rcases (o.uses v).2 with _ | u
    · exact fun _ _ => by simp
    · refine leaves_seq (leaves_fix M₁ u v) fun M' e => ?_
      dsimp only; rw [← bind_pure (Notes.reveal ..)]
      exact leaves_seq (leaves_reveal M' v) fun _ z u' w' => by rw [z, e]; simp [eq_comm]
  · have fin (u w) := (h₂ u w).trans ((or_congr_left (h₁ u w)).trans or_assoc)
    dsimp only; split_ifs; exacts [leaves_then _ fun _ => fin, fin]
theorem leaves_thin (h : Kept R C B M S) {y : Post W} (al : B.Allows R C y) : Leaves (fun r => Kept R C (B.after y r.1) r.2.1 r.2.2) (thin R C C' y B (M, S)) := by
  have mp {γ δ : Type} {P : δ → Prop} {f : γ → δ} (q : OnCells R γ) (e : ∀ a, P (f a)) : Leaves P (f <$> q) := by rw [← bind_pure_comp]; exact leaves_then _ e
  cases y with
  | hash z => exact mp _ fun _ => h.other al trivial _
  | key => exact mp _ fun _ => h.other al trivial _
  | count => exact mp _ fun _ => h.other al trivial _
  | vote => rw [thin, onCells_eq, ev_map]; exact mp _ fun _ => h.other al trivial _
  | send N v x j last =>
    refine leaves_seq (leaves_supply _ _ _) fun b hb => ?_
    rw [← bind_pure_comp]
    exact leaves_seq (leaves_via (leaves_saying (fun M v => by split_ifs; exacts [leaves_reveal M v, rfl]) _ last) _) fun r e => h.send al e hb _
  | bare o N v x j s =>
    refine leaves_seq (leaves_supply _ _ _) fun b hb => ?_
    rw [← bind_pure_comp]
    exact leaves_seq (leaves_via (leaves_showing _ o s) _) fun r e => h.bare al e hb _

end LargeRobust.Wire.Board
