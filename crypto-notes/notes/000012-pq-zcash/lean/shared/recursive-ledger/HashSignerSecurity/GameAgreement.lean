import HashSignerSecurity.GoodEvents
open Finset BigOperators Classical Function
namespace HashSigs.OracleWorlds
variable {t : Ty} {Q : t.U → ℕ} [Nonempty t.Out] [Nonempty t.Dig] (A : AbsDig t) (mk : t.Ad → List t.Val → t.Msg)

theorem top_pub (V : t.Ad → t.Out) : ¬ A.hid V (.inl A.top) := fun h => by
  obtain ⟨c, h1, h2, _⟩ := A.hid_up V _ h
  exact A.top_open V c h1 h2
theorem covd_F {ω : Om t Q} {u s} (h : covd A ω u s) : A.isF s := by
  obtain ⟨j, h⟩ := h; exact A.sel_F _ _ h
theorem open_pub {ω : Om t Q} {u T} (h : ∀ c ∈ A.kids T, ¬ hidc A ω u c) :
    ¬ A.hid (ω.V u) (.inl T) := fun k => by
  obtain ⟨c, h1, h2, h3⟩ := A.hid_up _ _ k
  exact h c h1 ⟨h2, fun s hs hc => h3 s hs (covd_F A hc)⟩

structure Agree (ω ω' : Om t Q) (θ : Hist t) (q : Qry t) : Prop where
  p : ω'.p = ω.p
  L : ω'.L = ω.L
  B11 : ω'.B11 = ω.B11
  B9 : ω'.B9 = ω.B9
  B12 : ω'.B12 = ω.B12
  c : ∀ u, q = .corrupt u ∨ cor θ u → ω'.seed u = ω.seed u ∧ ω'.k1 u = ω.k1 u ∧ ω'.k2 u = ω.k2 u ∧
    ω'.S u = ω.S u ∧ ω'.R u = ω.R u ∧ ω'.V u = ω.V u
  V : ∀ u T, ¬ A.hid (ω.V u) (.inl T) → ω'.V u T = ω.V u T
  S : ∀ u s, ¬ hidc A ω u (.inr s) → ω'.S u s = ω.S u s
  R : ∀ u o m, q = .sign u m → ω'.R u (o, m) = ω.R u (o, m)
  H : ∀ x, q = .evH x → ω'.H x = ω.H x
  H8 : ∀ x, (q = .ev8 x ∨ ∃ u, ω.p u = x.1 ∧ cor θ u) → ω'.H8 x = ω.H8 x
  Z8 : ∀ x, (q = .ev8 x ∨ ∃ u, ω.p u = x.1 ∧ q = .sign u x.2.2) → ω'.Z8 x = ω.Z8 x

theorem hidc_congr {ω ω' : Om t Q} (hL : ω'.L = ω.L)
    (hV : ∀ u T, ¬ A.hid (ω.V u) (.inl T) → ω'.V u T = ω.V u T) : hidc A ω' = hidc A ω := by
  funext u c
  simp only [hidc, covd, hL, A.hid_congr _ _ (hV u)]

theorem Agree.ideal {ω ω' : Om t Q} {θ q} (g : Agree A ω ω' θ q) :
    ideal A mk ω' θ q = ideal A mk ω θ q := by
  have hh : ∀ u, A.hid (ω'.V u) = A.hid (ω.V u) := fun u => A.hid_congr _ _ (g.V u)
  have ht : ∀ u, ω'.V u A.top = ω.V u A.top := fun u => g.V u _ (top_pub A _)
  have hc : covd A ω' = covd A ω := by funext u s; simp only [covd, g.L]
  have hv : ∀ u (Op : Set t.Sec), (∀ s ∈ Op, cor θ u ∨ covd A ω u s) →
      A.view (ω'.V u) (ω'.S u) Op = A.view (ω.V u) (ω.S u) Op := by
    intro u Op hO
    simp only [AbsDig.view, hh]
    congr 1
    · funext T; split_ifs with k
      · rfl
      · rw [g.V u T k]
    · funext s; split_ifs with k
      · rfl
      · by_cases k2 : cor θ u
        · rw [(g.c u (Or.inr k2)).2.2.2.1]
        · rw [g.S u s fun k3 => k ⟨k3.1, fun k4 => k3.2 s rfl ((hO s k4).resolve_left k2)⟩]
  have h8c : ∀ x, ω'.H8 x = ω.H8 x → h8 ω' θ x = h8 ω θ x := fun x hx =>
    ovr_congr (fun i => by simp only [listedAt, g.p, ht]) (fun i _ => by rw [g.L]) hx
  cases q with
  | pub u => simp only [OracleWorlds.ideal, g.p, hv u ∅ (by simp)]
  | sign u m =>
    have hD : ∀ r, sigD ω' θ u r m = sigD ω θ u r m := by
      intro r
      simp only [sigD, g.p, ht, g.L]
      split_ifs with k
      · exact h8c _ (g.H8 _ (Or.inr ⟨u, rfl, k⟩))
      · rfl
      · rfl
    have hp : pk A ω' u m = pk A ω u m := by
      simp only [pk, g.p, fun o => g.R u o m rfl, fun r => g.Z8 (ω.p u, r, m) (Or.inr ⟨u, rfl, rfl⟩)]
    simp only [OracleWorlds.ideal, g.p, hD, hp, hc]
    split
    · rw [hv u ∅ (by simp)]
    · rw [hv u _ (fun s hs => hs.2)]
  | corrupt u => simp only [OracleWorlds.ideal, (g.c u (Or.inl rfl)).1]
  | evH x =>
    simp only [OracleWorlds.ideal]; congr 1
    have key : ∀ i : t.U × t.Ad, (cor θ i.1 ∨ ∀ c ∈ A.kids i.2, ¬ hidc A ω i.1 c) →
        ptH A mk ω' i = ptH A mk ω i ∧ ω'.V i.1 i.2 = ω.V i.1 i.2 := by
      rintro i (k | k)
      · obtain ⟨-, -, -, a, -, b⟩ := g.c _ (Or.inr k)
        simp only [ptH, g.p, a, b, and_self]
      · refine ⟨?_, g.V _ _ (open_pub A k)⟩
        simp only [ptH, g.p]
        rw [A.msg_congr]
        rintro (c | c) hc
        · simp only [Graph.cell]; rw [g.V _ _ fun z => k _ hc ⟨z, by simp⟩]
        · exact g.S _ _ (k _ hc)
    refine ovr_congr (fun i => ?_) (fun i hi => (key i hi.1).2) (g.H x rfl)
    rw [hidc_congr A g.L g.V]
    exact and_congr_right fun k => by rw [(key i k).1]
  | ev8 x => simp only [OracleWorlds.ideal, h8c x (g.H8 x (Or.inl rfl)), g.Z8 x (Or.inl rfl)]
  | b11 s =>
    simp only [OracleWorlds.ideal]; congr 1
    refine ovr_congr (fun u => and_congr_right fun k => by rw [(g.c u (Or.inr k)).1]) (fun u k => ?_)
      (by rw [g.B11])
    obtain ⟨-, a, b, -⟩ := g.c _ (Or.inr k.1)
    rw [a, b, g.p]
  | b9 s =>
    simp only [OracleWorlds.ideal]; congr 1
    exact ovr_congr (fun u => and_congr_right fun k => by rw [(g.c u (Or.inr k)).2.1])
      (fun u k => (g.c _ (Or.inr k.1)).2.2.2.1) (by rw [g.B9])
  | b12 s =>
    simp only [OracleWorlds.ideal]; congr 1
    exact ovr_congr (fun u => and_congr_right fun k => by rw [(g.c u (Or.inr k)).2.2.1])
      (fun u k => (g.c _ (Or.inr k.1)).2.2.2.2.1) (by rw [g.B12])

theorem cor_cons (q : Qry t) (a : Ans t) (θ : Hist t) (u) :
    cor ((q, a) :: θ) u ↔ q = .corrupt u ∨ cor θ u := asked_cons _ _ _
theorem ne_of_cor {q : Qry t} {a θ u u'} (h : ¬ cor ((q, a) :: θ) u) (k : q = .corrupt u' ∨ cor θ u') :
    u' ≠ u := fun e => h ((cor_cons _ _ _ _).2 (e ▸ k))
theorem ncor_tail {e : Qry t × Ans t} {θ u} (h : ¬ cor (e :: θ) u) : ¬ cor θ u :=
  fun k => h ((asked_cons _ _ _).2 (Or.inr k))

variable {ω : Om t Q} {θ : Hist t} {q : Qry t} {a : Ans t}
theorem ag1 {u} (v) (h : ¬ cor ((q, a) :: θ) u) : Agree A ω ((lSeed u).set ω v) θ q := by
  constructor <;> try (intros; rfl)
  intro u' k; simp [lSeed, ne_of_cor h k]
theorem ag2 {u} (v) (h : ¬ cor ((q, a) :: θ) u) : Agree A ω ((lKa u).set ω v) θ q := by
  constructor <;> try (intros; rfl)
  intro u' k; simp [lKa, ne_of_cor h k]
theorem ag3 {u} (v) (h : ¬ cor ((q, a) :: θ) u) : Agree A ω ((lKb u).set ω v) θ q := by
  constructor <;> try (intros; rfl)
  intro u' k; simp [lKb, ne_of_cor h k]
theorem upd2 {α β γ : Type} (f : α → β → γ) (a a' : α) (b b' : β) (v : γ) (h : ¬ (a' = a ∧ b' = b)) :
    update f a (update (f a) b v) a' b' = f a' b' := by
  by_cases k : a' = a
  · subst k; simp [update_of_ne (fun e => h ⟨rfl, e⟩)]
  · simp [update_of_ne k]
theorem ag4 {i : t.U × t.O × t.M} (v) (h : ¬ cor ((q, a) :: θ) i.1)
    (h2 : ¬ asked ((q, a) :: θ) (.sign i.1 i.2.2)) : Agree A ω ((lR i).set ω v) θ q := by
  constructor <;> try (intros; rfl)
  · intro u' k; simp [lR, ne_of_cor h k]
  · intro u o m k
    have := upd2 ω.R i.1 u i.2 (o, m) v fun e => h2 ((asked_cons _ _ _).2 (Or.inl (by rw [← e.1, ← e.2]; exact k)))
    convert this using 1
    simp only [lR]; congr!
theorem setV {i : t.U × t.Ad} (v) (h2 : hidc A ω i.1 (.inl i.2)) (u T)
    (k : ¬ A.hid (ω.V u) (.inl T)) : ((lV i).set ω v).V u T = ω.V u T :=
  upd2 _ _ _ _ _ _ fun e => k (by rw [e.1, e.2]; exact h2.1)
theorem ag5 {i : t.U × t.Ad} (v) (h : ¬ cor ((q, a) :: θ) i.1) (h2 : hidc A ω i.1 (.inl i.2)) :
    Agree A ω ((lV i).set ω v) θ q := by
  constructor <;> try (intros; rfl)
  · intro u' k; simp [lV, ne_of_cor h k]
  · exact setV A v h2
theorem ag6 {i : t.U × t.Sec} (v) (h : ¬ cor ((q, a) :: θ) i.1) (h2 : hidc A ω i.1 (.inr i.2)) :
    Agree A ω ((lS i).set ω v) θ q := by
  constructor <;> try (intros; rfl)
  · intro u' k; simp [lS, ne_of_cor h k]
  · intro u s k
    exact upd2 _ _ _ _ _ _ fun e => k (by rw [e.1, e.2]; exact h2)
theorem ag7 {x} (v) (h : ¬ asked ((q, a) :: θ) (.evH x)) : Agree A ω ((lH x).set ω v) θ q := by
  constructor <;> try (intros; rfl)
  · intro u' k; simp [lH]
  · intro y k
    have : y ≠ x := fun e => h ((asked_cons _ _ _).2 (Or.inl (e ▸ k)))
    simp [lH, this]
theorem ag8 {x} (v) (h : ¬ asked ((q, a) :: θ) (.ev8 x))
    (h2 : ∀ u, ω.p u = x.1 → ¬ cor ((q, a) :: θ) u ∧ ¬ asked ((q, a) :: θ) (.sign u x.2.2)) : Agree A ω ((lH8 x).set ω v) θ q := by
  constructor <;> try (intros; rfl)
  · intro u' k; simp [lH8]
  · intro y k
    have : y ≠ x := by
      rintro rfl
      rcases k with k | ⟨u, k1, k2⟩
      · exact h ((asked_cons _ _ _).2 (Or.inl k))
      · exact ncor_tail (h2 u k1).1 k2
    simp [lH8, this]
  · intro y k
    have : y ≠ x := by
      rintro rfl
      rcases k with k | ⟨u, k1, k2⟩
      · exact h ((asked_cons _ _ _).2 (Or.inl k))
      · exact (h2 u k1).2 ((asked_cons _ _ _).2 (Or.inl k2))
    simp [lH8, this]
end HashSigs.OracleWorlds
