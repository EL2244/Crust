import Model.AW.RoB
/-! The chance of a hit. -/
namespace E2E.AW.Ro
open MM Fields Classical Skel Skel.Dist Skel.Prog PF2 PW
attribute [local irreducible] unifT tab Rare batchDraw form phNo Hit keyO partAt textOf xorY usePts str late own
set_option exponentiation.threshold 600
variable {N n Q : Nat} {s : SE} {r : StS} {L : Lg N} {M a b : Nat} {E : Env} {k : FKey} {u : Us N}

theorem written_le (o l t) : ∀ z : Table Str (List Y), (z.flatMap (written s o l t)).length ≤ 268 * z.length
  | [] => Nat.zero_le _
  | e :: z => by
    have : (written s o l t e).length ≤ 268 := by
      unfold written; dsimp only; split
      · rw [List.length_zip, use_len]; split <;> omega
      · exact Nat.zero_le _
    have := written_le o l t z
    simp only [List.flatMap_cons, List.length_append, List.length_cons]; omega
theorem part_len {γ : Type} (p : γ → Bool) (l : List γ) : (l.filter p).length + (l.filter (not ∘ p)).length = l.length := by
  induction l with
  | nil => rfl
  | cons x l ih => cases e : p x <;> simp [e] <;> omega
variable {G : List Nat} (h : All n Q G s r L M a b)
include h
theorem go_corruption (m i) : Go E k n u (fun z r' L' M' => ∃ G, All n Q G z.2 r' L' M' (a - 0) (b - 0)) (eta s (.corruption m i)) r L M := fun x r' c => by
  simp only [funL, funG] at c
  split at c
  case h_2 => exact c.fail.elim
  next F e =>
  split at c
  · exact c.fail.elim
  next g =>
  cases c
  have g := Classical.not_not.1 g
  refine ⟨(rare_none _ _ Rat.le_refl).imp (fun _ z => (@of_decide_eq_true _ (propDecidable _) z).elim) (le_of_eq' (Rat.zero_mul _).symm),
    Nat.zero_le _, fun t => ⟨G, ?_⟩⟩
  have key : ∀ (p : Str × List Y → Bool) (W : Table Bytes Y), (∀ e, p e = true ↔ (s.rd e.1.1).map (·.m) = some m ∧ e.1.2.2.1 = i) →
      W.length ≤ 268 * (s.shut.filter p).length → All n Q G { s with tb := W ++ s.tb, shut := s.shut.filter (not ∘ p), C := E2E.upd s.C m (i :: s.C m) }
        { r with C := E2E.upd r.C m (i :: r.C m) } L M (a - 0) (b - 0) := fun p W hp w => by
    have l := part_len p s.shut
    refine h.grow (Link.corruption h.lnk e ⟨g.1, g.2.2.1⟩) (fun c x q => ⟨q, ?_⟩) (fun _ _ q => q) (fun z q => ⟨(List.mem_filter.1 q).1, fun x v o => ?_⟩)
      (fun z q => ?_) (by dsimp only; omega) (by simp only [List.length_append]; omega) (Nat.le_refl _) (Nat.le_refl _)
    · simp only [E2E.upd]; split
      · next v => rw [v]; exact List.subset_cons_self ..
      · exact List.Subset.refl _
    · simp only [E2E.upd]; split
      · next d =>
        refine fun y => (List.mem_cons.1 y).elim (fun y => ?_) fun y => o (d ▸ y)
        have := (List.mem_filter.1 q).2
        simp only [Function.comp, (hp z).2 ⟨by rw [v, ← d]; rfl, y⟩] at this; cases this
      · exact o
    · cases d : p z
      · exact .inl (List.mem_filter.2 ⟨q, by simp [d]⟩)
      · refine .inr fun x v => ?_
        have := (hp z).1 d
        rw [v] at this
        simp only [E2E.upd, if_pos (Option.some.inj this.1), this.2]; exact List.mem_cons_self
  simp only [List.partition_eq_filter_filter]
  have w := key _ _ (fun _ => decide_eq_true_iff) (written_le (s := s) (r.tru k u m i) (fun b => match r.h.bats[b]?, r.rd b with
    | some B, some (m', d, V) => if m' = m then low ((r.full k u B.f b m d V).out k B i) else .zero
    | _, _ => .zero) t.2 _)
  refine ⟨w.lnk, (w.inv.see fun t t' q => congrArg ([], ·) (Al.tabE fun c _ => ?_)).k, w.shut, w.was, w.tb, w.left⟩
  split
  · next d =>
    obtain ⟨x, d', rfl⟩ := Option.map_eq_some_iff.1 d
    exact (q c x d').1 i (by simp only [E2E.upd, if_true]; exact List.mem_cons_self)
  · rfl
theorem go_step (q : QS Job) (ha : q.isHash ≤ a) (hb : q.isMsg ≤ b) :
    Go E k n u (fun z r' L' M' => ∃ G, All n Q G z.2 r' L' M' (a - q.isHash) (b - q.isMsg)) (eta s q) r L M := by
  have lt : ∀ c i w, (∀ x y, s.rd c = some x → look s.dat (c, w.codes) = some y → i ∈ x.B.H ∧ i ∉ s.C x.m ∧ w.Late → q = .job c i w →
      Go E k n u (fun z r' L' M' => ∃ G, All n Q G z.2 r' L' M' (a - q.isHash) (b - q.isMsg)) (late s x c y i w) r L M) :=
    fun c i w x y h1 h2 g e => by subst e; exact go_late h h1 h2 ⟨g.1, g.2.1⟩ g.2.2 ha hb
  cases q with
  | hash x =>
    simp only [eta]; split
    · have := h.pay (c := 1) ha; have := h.left
      exact Go.bind (fun z r' L' M' w => w) (go_walk (Q := fun (z : Y × SE) r' L' M' => ∃ G, All n Q G z.2 r' L' M' (a - 1) (b - 0))
        (fun z L' M' w => ⟨G, h.grew ha w 0⟩) (walk_own h.inv (by omega) x))
    · intro y r' c
      obtain ⟨_, -, e⟩ := Can.map c; cases e
      exact ⟨G, h.idle (by exact h.lnk) _ _⟩
  | kg x => intro y r' c; obtain ⟨_, -, e⟩ := c; cases e; exact ⟨G, h.idle (by exact h.lnk) _ _⟩
  | share f C v =>
    intro y r' c
    simp only [funL, funG] at c; split at c
    · exact c.fail.elim
    · next g =>
      cases c
      exact ⟨G, h.keep (by exact Link.share h.lnk (Classical.not_not.1 g).2.2.2) (fun b x e => by exact ⟨e, if_neg (Nat.ne_of_lt (h.lnk.same.2.2 ▸ h.lnk.lt e))⟩)
        (fun _ _ e => by exact e) (by rfl) (by rfl) _ _⟩
  | sample f H xk =>
    intro y r' c
    simp only [funL, funG] at c; split at c
    · exact c.fail.elim
    · next g =>
      obtain ⟨d, p, e⟩ := c; cases e
      exact ⟨G, h.keep (by exact Link.sample h.lnk (Classical.not_not.1 g) p) (fun b x e => by exact ⟨e, rfl⟩) (fun _ _ e => by exact e) (by rfl) (by rfl) _ _⟩
  | ready c m d V =>
    intro y r' p
    simp only [funL, funG] at p; split at p
    · next B F e1 e2 =>
      split at p
      · next g =>
        cases p
        refine ⟨G, h.keep (by exact Link.ready h.lnk e1 e2 g) (fun b x e => ?_) (fun _ _ e => by exact e) (by rfl) (by rfl) _ _⟩
        refine ⟨(if_neg fun z : b = c => ?_).trans e, rfl⟩
        obtain ⟨_, _, -, w, -⟩ := h.lnk.rdy b x e
        rw [z, g.1] at w; cases w
      · exact p.fail.elim
    · exact p.fail.elim
  | lin c i w =>
    intro y r' p
    cases c <;> simp only [funL, funG] at p <;> repeat' split at p
    all_goals first | exact p.fail.elim | (cases p; exact ⟨G, h.idle (by exact h.lnk) _ _⟩)
  | job c i w =>
    cases w with
    | psi I M => exact fun y r' p => ⟨G, h.idle (lnk_job h.lnk p) _ _⟩
    | test I cs =>
      intro y r' p z r'' p'
      cases z with
      | data z => exact ⟨G, h.keep (by exact lnk_data (lnk_job h.lnk p) p') (fun b x e => by exact ⟨e, rfl⟩) (fun x y e => by rw [look_snoc, e]; rfl) (by rfl) (by rfl) _ _⟩
      | _ => exact go_fail
    | _ =>
      simp only [eta]; repeat' split
      all_goals first | exact go_fail | exact lt _ _ _ _ _ ‹_› ‹_› ‹_› rfl
  | corruption m i => exact go_corruption h m i
omit h in
theorem go_all {α : Type} (A : AdvS Job α) : ∀ {G s r} {L : Lg N} {M a b}, All n Q G s r L M a b → Budget QS.isHash A a → Budget QS.isMsg A b →
    Go E k n u (fun _ _ _ _ => True) (A.via eta s) r L M := by
  induction A with
  | ret x => exact fun _ _ _ => trivial
  | ask q f ih => exact fun h x y => Go.bind (fun z r' L' M' ⟨_, w⟩ => ih z.1 w (x.2 _) (y.2 _)) (go_step h q x.1 y.1)
  | coin d f ih => exact fun h x y c p => ih c h (x c p) (y c p)
end E2E.AW.Ro

namespace E2E.AW
open Skel Skel.Dist Ro
attribute [local irreducible] unifT
theorem hit : StHit := fun N α E k n u A qH qM x y => by
  have a : All (N := N) n qH [] {} {} [] (2 * qH * (3072 * n) + 128 * qM) qH qM :=
    ⟨⟨⟨rfl, rfl, rfl⟩, ⟨nofun, Nat.zero_le _, Nat.zero_le _⟩, nofun, nofun, nofun, nofun⟩, nofun, nofun, ⟨.nil, Nat.le_refl _, nofun⟩,
      Nat.le_of_eq (Nat.zero_add _), by rw [List.length_nil, Nat.sub_zero, Nat.mul_comm _ qH, Nat.mul_assoc 2]; omega⟩
  have b := ever_le (unifT (Lt N)) e0 _ _ _ (fun _ => 1) (Go.safe (E := E) (k := k) (u := u) [] (go_all A a x y)) (fun _ => by decide) fun _ _ _ => rfl
  simp only [Rat.one_mul] at b
  refine Rat.le_trans b ?_
  have c := Rat.mul_le_mul_of_nonneg_left (unifT (Lt N)).mass_le_one
    (Rat.mul_nonneg (Rat.natCast_nonneg (a := 2 * qH * (3072 * n) + 128 * qM)) e0)
  rwa [Rat.mul_one] at c

end E2E.AW
