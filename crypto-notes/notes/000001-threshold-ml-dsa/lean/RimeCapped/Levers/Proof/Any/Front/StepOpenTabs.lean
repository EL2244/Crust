import RimeCapped.Levers.Proof.Any.Front.Rules
/-! # Any T of N: the relation after Open -/
noncomputable section
namespace RimeCapped.Levers.Any.Middle
open Classical Finset Function Common Levers.Row
open scoped ENNReal
open Levers.Mid (idx top lowPads highPads Secret secret Hidden hidden)
open Levers.Front (found)
variable {G : Sharing} {D : Draws G} {a : Rho × Mat} {b h : ℕ} {t : St G} {ω : Hidden G.ρ} {U U' : Table D} {g vw : Dig} {u : Rec G}
  {S : Signers G} {list : Fin G.ρ.T → Dig × Dig} {sums : Fin G.ρ.K → G.ρ.Index} {n : Fin G.ρ.T} {pk : Public} {F : Bytes}
namespace Opening

theorem found_some {β : Type} [Zero β] {P : Fin G.ρ.T → Seed → β → Prop} {sd : Seed} {o} (e : found n sd P = some o) :
    o n = (sd, 0) ∧ ∀ m, m ≠ n → P m (o m).1 (o m).2 := by
  unfold found at e
  split at e
  · rename_i c
    cases e
    exact ⟨dif_pos rfl, fun l hl => by simp only [dif_neg hl]; exact (c l hl).choose_spec⟩
  · cases e
theorem found_none {β : Type} [Zero β] {P : Fin G.ρ.T → Seed → β → Prop} {sd : Seed} (e : found n sd P = none) :
    ∃ m, m ≠ n ∧ ∀ x p, ¬ P m x p := by
  by_contra c
  push_neg at c
  rw [found, dif_pos fun l hl => let ⟨x, p, q⟩ := c l hl; ⟨(x, p), q⟩] at e
  cases e
theorem joins_some {sd o} (e : joins t U' u g S list n vw sd = some o) :
    o n = (sd, 0) ∧ ∀ m, m ≠ n → U'.low g (S.at m) (o m).1 = some ((list m).1, some (o m).2) := by
  unfold joins at e
  split at e
  · exact found_some e
  · cases e
theorem order_inj (vw : Dig) (sds : Fin G.ρ.T → Seed) : Injective fun j : Fin G.ρ.K => cell (G := G) (.order vw sds j) :=
  fun _ _ e => by simpa using e
/-- The table of the direct game once the keys of the order are drawn. -/
def ordered (T : Table D) (vw : Dig) (o : Option (Fin G.ρ.T → Seed × LowPads G.ρ)) (keys : Fin G.ρ.K → G.ρ.Keys) : Table D :=
  o.elim T fun o => puts G.ρ.K (fun j => cell (.order vw (fun m => (o m).1) j)) keys T

/-- A view that all honest signers have opened, after one more Open. -/
theorem joins_after (H : Tabs a b t ω U U') (s : t.Sane) (hg : t.gid = some g) (hu : t.sessions[h]? = some u)
    (h1 : u.passed = 1) (hn : S.at n = u.i) (hl : list n = (u.cm, u.cm')) (hv : Viewed U' g F S list sums vw) {t' : St G} {sd y first}
    (e : t'.sessions = (t.put h (u.opened pk F S list sums vw sd y first)).sessions) (ej : ∀ x, (t.joined x).isSome → (t'.joined x).isSome)
    (ej' : (joins t U' u g S list n vw sd).isSome → (t'.joined vw).isSome) : Joins g t' U := by
  have m := List.mem_of_getElem? hu
  have old : ∀ x ∈ t.sessions, 2 ≤ x.passed → x ∈ t'.sessions := fun x hx c => e ▸ (St.mem_put s.shape hu).2 (.inr ⟨hx, fun q => by
    cases s.shape.eq (St.mem_all hx) (St.mem_all m) q; omega⟩)
  have same : ∀ x ∈ t.sessions, 2 ≤ x.passed → x.vw = vw → x.S = some S ∧ x.list = list := fun x hx c q => by
    obtain ⟨S', p1, p2, -⟩ := (H.shown g hg x hx).opened c
    obtain ⟨rfl, p3, -⟩ := H.clean'.view (q ▸ p2) hv
    exact ⟨p1, p3⟩
  intro w hw c S₀ hS p
  by_cases q : w.vw = vw
  swap
  · have back : ∀ x ∈ t'.sessions, x.vw = w.vw → x ∈ t.sessions := fun x hx r => by
      rcases (St.mem_put s.shape hu).1 (e ▸ hx) with rfl | z
      exacts [absurd r.symm q, z.1]
    exact ((H.guards g hg).opened w (back w hw rfl) c S₀ hS fun l hl => let ⟨x, hx, r⟩ := p l hl; ⟨x, back x hx r.2.2, r⟩).imp (ej _)
      (Or.imp_left fun ⟨x, hx, r⟩ => ⟨x, old x hx r.2.1.ge, r⟩)
  obtain ⟨rfl, e2⟩ : S₀ = S ∧ w.list = list := by
    rcases (St.mem_put s.shape hu).1 (e ▸ hw) with rfl | z
    · exact ⟨(Option.some.inj hS).symm, rfl⟩
    · exact ⟨Option.some.inj ((show w.S = some S₀ from hS).symm.trans (same w z.1 c q).1), (same w z.1 c q).2⟩
  rw [q, e2]
  by_cases mates : t.Mates S₀ u.i fun v => v.stage = 2 ∧ v.vw = vw
  · rcases f : joins t U' u g S₀ list n vw sd with _ | o
    swap; · exact .inl (ej' (by rw [f]; rfl))
    rw [joins, if_pos mates] at f
    obtain ⟨k, hk, no⟩ := found_none f
    refine .inr (.inr ⟨k, fun x r z => ?_⟩)
    by_cases honest : S₀.at k ∈ G.C.1
    · refine no x r ((H.same _ ?_).symm.trans z)
      rintro (⟨d, c⟩ | ⟨y, hy, c⟩)
      · cases c
      · rw [c.2.1] at honest
        exact (List.mem_append.1 hy).elim (fun c => (s.well y c).honest honest) fun c => s.buried y c honest
    · obtain ⟨v, hv', v1, v2, v3⟩ := mates (S₀.at k)
        (mem_erase.2 ⟨fun c => hk (Signers.at_inj S₀ (c.trans hn.symm)), mem_sdiff.2 ⟨Signers.at_mem S₀ k, honest⟩⟩)
      have w2 : 2 ≤ v.passed := by have := (s.well v hv').stage; omega
      obtain ⟨-, -, -, p3⟩ := (H.shown g hg v hv').opened w2
      obtain ⟨S', k', r1, r2, r3⟩ := (s.well v hv').listed w2
      obtain ⟨r4, r5⟩ := same v hv' w2 v3
      cases r1.symm.trans r4
      cases Signers.at_inj S₀ (r2.trans v1)
      rw [r2, ← r5, r3] at no
      exact no _ _ p3
  · simp only [St.Mates, not_forall] at mates
    obtain ⟨l, hl', no⟩ := mates
    obtain ⟨x, hx, x1, x2, x3⟩ := p l (mem_of_mem_erase hl')
    have hx' : x ∈ t.sessions := by
      rcases (St.mem_put s.shape hu).1 (e ▸ hx) with rfl | z
      exacts [absurd x1.symm (ne_of_mem_erase hl'), z.1]
    have st : x.stage ≠ 2 := fun c => no ⟨x, hx', x1, c, x3.trans q⟩
    by_cases two : x.passed = 2
    · exact .inr (.inl ⟨x, hx, x3.trans q, two, by have := (s.well x hx').stage; omega⟩)
    obtain ⟨r1, r2⟩ := same x hx' x2 (x3.trans q)
    have r3 := ((H.shown g hg x hx').refined (by omega) S₀ r1).2.1 n
    rw [r2, hl, hn] at r3
    have r4 := (H.own g hg u m).1
    rw [Rec.seed, if_pos (by omega)] at r4
    obtain ⟨-, -, r5, -⟩ := H.clean.low (H.sub _ _ r3) r4
    exact (H.open_of_some r3 (.inr ⟨u, St.mem_all m, hg, rfl, r5, by omega⟩)).elim

theorem opened_tabs (H : Tabs a b t ω U U') (s : t.Sane) (hg : t.gid = some g) (hu : t.sessions[h]? = some u)
    (h0 : u.stage = 1) (hn : S.at n = u.i) (hl : list n = (u.cm, u.cm')) (hv : Viewed U' g F S list sums vw)
    (hpk : pk = (a, t.key.getD 0))
    (fresh : ∀ sds j, sds n = (ω u.run).sd → U'.order vw sds j = none) :
    let o := joins t U' u g S list n vw (ω u.run).sd
    (∀ x, o = some x → ∀ j, U (cell (.order vw (fun m => (x m).1) j)) = none) ∧ ∀ keys,
      let v := opened a t U' h u g pk F S list sums n vw (ω u.run).sd (ω u.run).y keys
      Tabs a (b + G.ρ.K) v.1 ω (ordered U vw o keys) v.2 := by
  intro o
  have m := List.mem_of_getElem? hu
  have h1 : u.passed = 1 := by have := (s.well u m).stage; omega
  have none' (x) (e : o = some x) (j) : U'.order vw (fun m => (x m).1) j = none := fresh _ j (congrArg Prod.fst (joins_some e).1)
  have none (x) (e : o = some x) (j) : U (cell (.order vw (fun m => (x m).1) j)) = none := (H.same _ not_covered_order).trans (none' x e j)
  refine ⟨none, fun keys => ?_⟩
  let u' := u.opened pk F S list sums vw (ω u.run).sd (ω u.run).y (t.books u.i).next
  have own := H.own g hg u m
  simp only [Own, Rec.seed, Rec.seed', Rec.nonces, Rec.pads, h1, Nat.reduceLT, if_true] at own
  have blank : U'.low g u.i (ω u.run).sd = .none := H.blank _ (.inr ⟨u, St.mem_all m, hg, rfl, rfl, by omega⟩)
  have gr := Grows.update blank (u.cm, some (lowPads a.2 u.sent (ω u.run).y))
  have s1 := H.toBase.show_low (u' := u') hg hu ⟨rfl, rfl, rfl⟩ ⟨by omega, le_rfl, by simp [u', Rec.opened]⟩ own.1
    (by simpa [Own, Rec.seed, Rec.seed', Rec.nonces, Rec.pads, u', Rec.opened] using own)
    ⟨fun _ => ⟨S, rfl, hv.grows gr, update_self ..⟩, fun c => by simp [u', Rec.opened] at c, fun c => by simp [u', Rec.opened] at c⟩
    (fun k j c => H.unread u (St.mem_all m) k j (.inl ⟨.inl h0, by simpa [Rec.Pending, u', Rec.opened] using c⟩)) hpk
  have guard {t' : St G} (e : t'.sessions = (t.put h u').sessions) (e1 : t'.gid = t.gid) (ea : t'.aims = t.aims)
      (ej : ∀ x, (t.joined x).isSome → (t'.joined x).isSome) (ej' : o.isSome → (t'.joined vw).isSome) : ∀ g' ∈ t'.gid, Guards g' t' U := fun g' c => by
    cases hg.symm.trans (e1 ▸ c)
    exact ⟨joins_after H s hg hu h1 hn hl hv e ej ej',
      (H.guards g hg).revealed.put s.shape hu e (fun _ => ea ▸ id) rfl fun c => by simp [u', Rec.opened] at c⟩
  show Tabs a _ { t.put h u' with books := _, joined := o.elim _ _ } ω (o.elim _ _) (o.elim _ _)
  rcases ho : o with _ | x
  · refine ⟨Base.mono (Base.frame s1 ?_ ?_) le_self_add, guard rfl rfl rfl (fun _ => id) (by rw [ho]; nofun), Seals.frame H.seals ?_⟩
    exacts [⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩]
  obtain ⟨x1, x2⟩ := joins_some ho
  have s2 := s1.puts_open (order_inj vw fun m => (x m).1) (fun _ => not_covered_order) (none x ho) keys fun _ => rfl
  have gr' := Grows.puts (T := update U' (cell (.low g u.i (ω u.run).sd)) (some (u.cm, some (lowPads a.2 u.sent (ω u.run).y))))
    (c := fun j => cell (.order vw (fun m => (x m).1) j)) (fun j => (update_of_ne (by simp) _ _).trans (none' x ho j)) keys
  refine ⟨s2.of_eq ⟨rfl, rfl, rfl, rfl⟩ (fun g' c vw' J hJ => ?_) s2.aims s2.aimed, fun g' c => Guards.puts ?_
    (c := fun j => .order vw (fun m => (x m).1) j) keys fun _ _ _ => ⟨nofun, nofun⟩,
    Seals.puts (Seals.frame H.seals (by exact ⟨rfl, rfl, rfl, rfl, rfl⟩)) (c := fun j => .order vw (fun m => (x m).1) j) keys⟩
  · change update t.joined vw _ vw' = some J at hJ
    by_cases q : vw' = vw
    swap; · rw [update_of_ne q] at hJ; exact s2.joined g' c vw' J hJ
    subst q
    rw [update_self] at hJ
    cases hJ
    cases hg.symm.trans c
    refine ⟨(hv.grows gr).grows gr', fun j => puts_self (order_inj _ _) keys j, update (fun m => (x m).2) n (lowPads a.2 u.sent (ω u.run).y),
      fun k => ?_, fun j => ?_⟩
    · by_cases q : k = n
      · subst q
        simp only [update_self, x1, hn, hl]
        exact gr' _ _ (update_self ..)
      · rw [update_of_ne q]; exact gr' _ _ (gr _ _ (x2 k q))
    · dsimp only
      rw [← add_sum_erase _ _ (mem_univ n), ← add_sum_erase _ (fun k => update (fun m => (x m).2) n _ k j) (mem_univ n), update_self, x1,
        sum_congr rfl fun k hk => congrFun (update_of_ne (f := fun m => (x m).2) (ne_of_mem_erase hk) _) j]
      simp only [lowPads, Pi.zero_apply]; abel
  refine guard (by rfl) (by rfl) (by rfl) (fun z c => ?_) (fun _ => ?_) g' c
  · show (update t.joined vw _ z).isSome
    by_cases q : z = vw
    · subst q; rw [update_self]; rfl
    · rwa [update_of_ne q]
  · show (update t.joined vw _ vw).isSome
    rw [update_self]; rfl
end Opening
end RimeCapped.Levers.Any.Middle
