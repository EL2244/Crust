import Twins.HiddenLeafEvent
import Twins.SimulatedMemoVerifier
/-! Extraction beside simulated proofs (the branch, its call unlisted): the chance. -/
open Classical
namespace LazyTwins.Sys
variable {T : Ty} {S : Sys T} {D0 : L T} [Fintype T.V] [Nonempty T.V] {J : Type} [Fintype J]
  {fam : T.PD → J} {p εf : ℝ} {ε : J → ℝ} {t : J → ℕ} {a Q : ℕ}
/-- κ less δ_K; in a light twin the ledger row is empty -/
noncomputable def kapL (light : Prop) (p : ℝ) (ε : J → ℝ) (t : J → ℕ) (εf : ℝ) (a Q : ℕ) : ℝ :=
  kapRows p ε t εf a Q - if light then Q ^ 2 / 2 * p + Q * (p + p ^ 2) else 0
theorem budget_beside_sim {light : Prop} (R : S.RareRows fam p ε t εf a) (l : light → ∀ c, ¬ S.isApp c) (m : Marks T) {α}
    (P : P T α) (f : Free (S.EvSim m) D0) (Q : ℕ) : pr P D0 (S.Hits (S.EvSim m) Q) ≤ kapL light p ε t εf a Q := by
  have X := (stepEv_badCoin R fun D _ => m.pub D).mono (Y := fun F c v => (S.IsFold c ∨ ¬ m.own F c) ∧ S.BadCoin (m.pub F) c v)
    fun _ _ _ x => x.2
  unfold kapL; split_ifs with i
  swap
  · rw [sub_zero]; exact budget_any_event R X P f Q
  have n : ∀ D c v, ¬ S.RowL D c v := fun D c v h => by
    have := h.1
    unfold cls at this
    cases e : S.parse c with
    | none => simp [e, l i c] at this
    | some x => cases x <;> simp [e, Ent.cls] at this
  rw [kapRows, add_sub_cancel_right]
  exact shows_or (fun D c v => (rows_iff R X D c v).trans (or_iff_left (n D c v))) f (fun f => shows_or
    (fun _ _ _ => .rfl) f (fun f => shows_or (by simp) f (rowsN R X Finset.univ) (rowF R X)) (rowH R)) (rowR R)
/-- Any caller and any marks: extraction from the public log fails only by an event of the budget, by the hidden-leaf event
(the marks lose their shape) or by the branch event (a table read uses the branch). -/
theorem sim_any (H : S.Sound) (R : S.RareRows fam p ε t εf a) (K : S.Keys D0) (m : Marks T) (f : Free (S.EvSim m) D0)
    {α} {P : P T α} (b : ∀ r E, Ends P D0 r E → ∀ D, D <:+ E → Free (S.EvSim m) D.tail → S.size D ≤ Q) :
    pr P D0 (fun E => ¬ Free (S.EvSim m) E ∨ ¬ S.AlwaysSim m D0 E) ≤ kapRows p ε t εf a Q + pr P D0 fun E =>
      Free (S.EvSim m) E ∧ ∃ F, D0 <:+ F ∧ F <:+ E ∧ (¬ S.Shape m D0 F ∨ S.Uses m F) := by
  refine (pr_mono fun r E e n => ?_).trans (pr_or.trans (add_le_add (budget_any_event R
    ((stepEv_badCoin R fun D _ => m.pub D).mono fun _ _ _ x => x.2) P f Q) le_rfl))
  by_cases g : Free (S.EvSim m) E
  · refine .inr ⟨g, by_contra fun x => n.elim (· g) fun n => n (alwaysSim H K g fun F u v => ?_)⟩
    exact ⟨by_contra fun y => x ⟨F, u, v, .inl y⟩, fun y => x ⟨F, u, v, .inr y⟩⟩
  · exact .inl ((first_event g).imp fun D y => ⟨y.1, b r E e D y.1 y.2.1, y.2.2⟩)
variable {Sl X : Type} [Fintype Sl] {N A q : ℕ} {η : ℝ} {ω : Fin N → Sl} {G : SG T Sl N}
omit [Nonempty T.V] in
theorem play_end {s : St T N} {l D r E} (w : S.Salted η G l q) (hl : ∀ c ∈ l, get D c ≠ none)
    (x : Ends (S.play ω G s) D r E) : r = some (S.adv ω (get E) G s).2 ∧ S.size E ≤ S.size D + q := by
  have up : ∀ {l : List T.C} {D : L T} {c v}, (∀ c ∈ l, get D c ≠ none) → ∀ x ∈ c :: l, get ((c, v) :: D) x ≠ none :=
    fun {l D c v} h x m => by
      by_cases e : c = x
      · simp [get, e]
      · simpa [get, e] using h x ((List.mem_cons.1 m).resolve_left (Ne.symm e))
  induction G generalizing s l q D with
  | stop => cases x; exact ⟨rfl, Nat.le_add_right _ _⟩
  | ask a k ih => exact ih w hl x
  | call c k ih =>
    unfold Salted at w
    cases x with
    | old g x =>
      simp only [adv, x.keep _ _ g]
      split_ifs at w
      exacts [ih _ (w _) hl x, (ih _ (w.2 _) (List.forall_mem_cons.2 ⟨by simp [g], hl⟩) x).imp_right (by omega)]
    | @new _ _ v _ _ _ g x =>
      simp only [adv, x.keep c v (by simp [get])]
      rw [if_neg fun m => hl c m g] at w
      have := size_cons_le (S := S) (D := D) (c, v)
      exact (ih _ (w.2 _) (up hl) x).imp_right (by omega)
  | hide f k ih =>
    by_cases n : s.pb.n < N <;> simp only [play, adv, n, dite_true, dite_false] at x ⊢
    swap
    · cases x; exact ⟨rfl, Nat.le_add_right _ _⟩
    have := w.2.2.1
    cases x with
    | old g x => simp only [x.keep _ _ g]; exact (ih _ (w.2.2.2 _) hl x).imp_right (by omega)
    | @new _ _ v _ _ _ g x =>
      simp only [x.keep (f (ω ⟨_, n⟩)) v (by simp [get])]
      have := size_cons_le (S := S) (D := D) (f (ω ⟨_, n⟩), v)
      exact (ih _ (w.2.2.2 _) (fun c m => up hl c (List.mem_cons_of_mem _ m)) x).imp_right (by omega)
  | shw j k ih =>
    by_cases n : s.pb.lo ≤ j ∧ j < s.pb.n <;> simp only [play, adv, n, and_self, ite_true, ite_false] at x ⊢
    · exact ih _ (w _) hl x
    · cases x; exact ⟨rfl, Nat.le_add_right _ _⟩
/-- The end of the game: at every moment all open calls lie in the public log, what TV (either memo) accepts
on it is settled, and what is settled unfolds, read from it, down to nodes that share step 1 with an attempt, with no use of the branch. -/
def Won (S : Sys T) (ω : Fin N → Sl) (G : SG T Sl N) (D0 : L T) (brn : T.Id → T.W → Prop) (E : L T) : Prop :=
  S.AlwaysSim (S.marks ω G D0 brn) D0 E ∧ ∀ F, D0 <:+ F → F <:+ E →
    let m := S.marks ω G D0 brn
    (∀ c v, get (S.now ω G D0 F).pb.Hs c = some v → get (m.pub F) c = some v) ∧
    ∀ u, (S.AccM (m.pub F) u ∨ ∃ b, S.Plain b (m.req F) ∧ S.AccBoth b (m.pub F) u) → S.Settled (m.pub F) u
theorem sim_game' [Nonempty Sl] {light : Prop} (H : S.Sound) (R : S.RareRows fam p ε t εf a)
    (l : light → ∀ c, ¬ S.isApp c) (K : S.Keys D0) (f : Free S.Ev D0)
    (su : ∀ x ∈ D0, S.parse x.1 = none) (η0 : 0 ≤ η) {ix : T.C → X} {τ : ℕ → X}
    (hA : ∀ x, (Finset.univ.filter fun i : Fin N => τ i = x).card ≤ A) (w : S.Salted η G (D0.map (·.1)) q)
    (tg : G.Tagged ix τ 0) (brn : T.Id → T.W → Prop) :
    avg (fun ω => pr (S.play ω G (st0 D0)) D0 fun E =>
      ¬ (S.Won ω G D0 brn E ∧ Free (S.EvSim (S.marks ω G D0 brn)) E ∧ ¬ (S.now ω G D0 E).bad)) ≤
      kapL light p ε t εf a (S.size D0 + q) + A * (D0.length + q) * η +
      avg fun ω => pr (S.play ω G (st0 D0)) D0 fun E =>
        Free (S.EvSim (S.marks ω G D0 brn)) E ∧ ¬ (S.now ω G D0 E).bad ∧
        ∃ F, D0 <:+ F ∧ F <:+ E ∧ S.Uses (S.marks ω G D0 brn) F := by
  have nd : (D0.map (·.1)).Nodup ∧ ∀ m, Free (S.EvSim m) D0 := by
    clear K w
    induction D0 with
    | nil => exact ⟨.nil, fun _ => trivial⟩
    | cons x D ih =>
      obtain ⟨i, j⟩ := ih f.tail fun y m => su y (List.mem_cons_of_mem _ m)
      exact ⟨List.nodup_cons.2 ⟨get_none_iff.1 f.1, i⟩, fun m => ⟨f.1, fun e => f.2.1 (e.imp_right (.imp_left
        fun ⟨_, _, y, _⟩ => by cases (su x List.mem_cons_self).symm.trans y)), j m⟩⟩
  have en := fun ω r E => play_end (ω := ω) (s := st0 D0) (r := r) (E := E) w fun c m e => get_none_iff.1 e m
  refine le_trans ?_ (add_le_add (add_le_add (avg_const (Ω := Fin N → Sl) _).le (bLeaf_le η0 hA nd.1 w tg)) le_rfl)
  rw [← avg_add, ← avg_add]
  refine avg_mono fun ω => ?_
  have b : pr (S.play ω G (st0 D0)) D0 (fun E => (S.now ω G D0 E).bad) ≤ S.bLeaf ω G (st0 D0) :=
    ex_mono fun r E e => by
      by_cases h : (S.now ω G D0 E).bad
      · rw [if_pos h, if_pos ⟨_, (en ω r E e).1, h⟩]
      · rw [if_neg h]; split_ifs <;> norm_num
  have k := budget_beside_sim R l _ (S.play ω G (st0 D0)) (nd.2 (S.marks ω G D0 brn)) (S.size D0 + q)
  refine (pr_mono fun r E e n => ?_).trans (pr_or.trans (add_le_add (pr_or.trans (add_le_add k b)) le_rfl))
  by_contra x
  simp only [not_or] at x
  obtain ⟨⟨x1, x2⟩, x3⟩ := x
  have g : Free (S.EvSim (S.marks ω G D0 brn)) E := by_contra fun y => x1 ⟨E, List.suffix_rfl, (en ω r E e).2, y⟩
  have s := fun F => shape (F := F) (brn := brn) w e (g.mono fun _ _ _ => .inl) x2
  refine n ⟨⟨alwaysSim H K g fun F u v => ⟨(s F u v).1, fun y => x3 ⟨g, x2, F, u, v, y⟩⟩, fun F u v =>
    ⟨fun c y z => ((s F u v).1.free (g.suffix v)).get ((s F u v).2 (get_mem z)), ?_⟩⟩, g, x2⟩
  have kF := (s F u v).1.keys K (g.suffix v) u
  rintro o (⟨_, _, _, i, j⟩ | ⟨b, i, j⟩)
  exacts [.of_TVm kF (apartClash ((s F u v).1.free (g.suffix v))) i j, j.settled H (s F u v).1 kF (g.suffix v) i]
/-- **Extraction beside simulated proofs, extraction half.** Salts are uniform, at most A for each index (attempts).
The last term is the branch event, which beside_sim bounds by the stops and prg through a run without s. -/
theorem sim_game [Nonempty Sl] {light : Prop} (H : S.Sound) (R : S.RareRows fam p ε t εf a)
    (l : light → ∀ c, ¬ S.isApp c) (K : S.Keys D0) (f : Free S.Ev D0)
    (su : ∀ x ∈ D0, S.parse x.1 = none) (η0 : 0 ≤ η) {ix : T.C → X} {τ : ℕ → X}
    (hA : ∀ x, (Finset.univ.filter fun i : Fin N => τ i = x).card ≤ A) (w : S.Salted η G (D0.map (·.1)) q)
    (tg : G.Tagged ix τ 0) (brn : T.Id → T.W → Prop) :
    avg (fun ω => pr (S.play ω G (st0 D0)) D0 fun E => ¬ S.Won ω G D0 brn E) ≤
      kapL light p ε t εf a (S.size D0 + q) + A * (D0.length + q) * η +
      avg fun ω => pr (S.play ω G (st0 D0)) D0 fun E => ¬ (S.now ω G D0 E).bad ∧
        ∃ F, D0 <:+ F ∧ F <:+ E ∧ S.Uses (S.marks ω G D0 brn) F :=
  (avg_mono fun _ => pr_mono fun _ _ _ n x => n x.1).trans ((sim_game' H R l K f su η0 hA w tg brn).trans
    (add_le_add le_rfl (avg_mono fun _ => pr_mono fun _ _ _ x => x.2)))
end LazyTwins.Sys
