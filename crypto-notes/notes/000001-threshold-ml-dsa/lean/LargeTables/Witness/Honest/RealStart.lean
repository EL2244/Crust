import LargeTables.Witness.Honest.RealPoint

/-! # An honest batch: salts and starts from any state -/
noncomputable section
namespace LargeTables.Setting
open Finset Function Classical Common SeedEngine Program Witness.Honest
variable {G : Setting} {T : Type} {o : (z : G.Hash) → T → PMF (Hash.Ans G z × T)} {C' : Finset G.H} {X : G.Profile} {n : ℕ}

theorem draws_on {s : G.Real × T} (hk : s.1.parties.known.isSome) (hc : ∀ j, s.1.salts.count j = n) :
    ∀ r ∈ (lawWith (hostOn o C' X) (all fun j => call (R := Call.Ans G) (Call.draw j)) s).support,
      (r.2.1.parties = s.1.parties ∧ r.2.1.store = s.1.store ∧ r.2.1.memory = s.1.memory ∧ r.2.2 = s.2) ∧
      ∀ j, r.1 j = r.2.1.salts.newest j ∧ (r.1 j).isSome ∧ r.2.1.salts.count j = n + 1 := by
  refine all_inv (Q := fun u : G.Real × T => u.1.parties = s.1.parties ∧ u.1.store = s.1.store ∧ u.1.memory = s.1.memory ∧ u.2 = s.2)
    (pre := fun j (u : G.Real × T) => u.1.salts.count j = n)
    (post := fun j (b : Option G.Dg) (u : G.Real × T) => b = u.1.salts.newest j ∧ b.isSome ∧ u.1.salts.count j = n + 1) ?_ ⟨rfl, rfl, rfl, rfl⟩ hc
  intro j u q c r hr
  simp only [lawWith_call, hostOn, under, engine, q.1, hk, notMem_empty, not_false_eq_true, and_self, if_true, lawWith_map, lawWith_sample, PMF.map_comp,
    PMF.mem_support_map_iff] at hr
  obtain ⟨a, -, rfl⟩ := hr
  refine ⟨⟨rfl, q.2⟩, by simp [Salts.draw, c], fun l hl => ?_⟩
  simp [Salts.draw, hl]
theorem hostOn_start {s : G.Real} {j : G.H} {x : G.Name} {y : G.Request} (hx : X x = some y) (hs : s.salts.newest j = some (y.salt j))
    (hg : ∀ ρ w, (y.prog.given j s.store (s.memory j) ρ w).isSome) (p : G.Priv) (u : T) : hostOn o C' X (.start j x p) (s, u) =
    (o (.name x) u).map fun a =>
      let L : G.Live := { prog := y.prog, rid := a.1, priv := p, given := fun ρ w => (y.prog.given j s.store (s.memory j) ρ w).getD 0 }
      (some (a.1, L.message (s.parties.table ∅ C' y.prog) j), { s with
        parties := { s.parties with runs := put s.parties.runs j (s.salts.count j) (.live L) }, salts := s.salts.spend j }, a.2) := by
  simp only [hostOn, under, engine, hx, hs, hg, implies_true, and_self, if_true, lawWith_map, lawWith_call, PMF.map_comp]
  rfl
variable (C') in
/-- What stays fixed in a batch from the state s. -/
def fixedOf (P : G.Program) (B : Finset G.H) (fix : G.Dg → (G.H → G.Listed) → G.H → G.Drafts) (priv : G.H → G.Priv) (s : G.Real) (rid : G.Dg) : G.Fixed :=
  let t := s.parties.table ∅ C' P
  ⟨P, B, t, rid, priv, fun j ρ w => (P.given j s.store (s.memory j) ρ w).getD 0, fix rid fun l => P.list rid l (t.deal rid, priv l)⟩
def opening (rid : G.Dg) : G.Moving := ⟨0, 0, 0, [], rid, 0⟩
variable {P : G.Program} {B : Finset G.H} {fix : G.Dg → (G.H → G.Listed) → G.H → G.Drafts} {priv : G.H → G.Priv} {s : G.Real} {rid : G.Dg}
theorem fixedOf_ok (ok : G.Ok) (g : P.Good) (hc : P.Corrects fix) (hB : #B = G.f) (hg : Given P s.store s.memory) :
    (fixedOf C' P B fix priv s rid).Ok ∧ (fixedOf C' P B fix priv s rid).Holds (opening rid) := by
  have okF : (fixedOf C' P B fix priv s rid).Ok := ⟨ok, g, hB, hc _ _ _, fun ρ x _ => hg.2 ρ x⟩
  have d := g.depth
  exact ⟨okF, ⟨Fixed.alg_zero okF _, rfl, fun c => absurd rfl c, fun c => by simp [opening] at c, fun c => by simp [opening] at c⟩, Fixed.made_zero⟩
theorem lists_opening (j : G.H) : (match (fixedOf C' P B fix priv s rid).msgs (opening rid) j with | .deal _ l => l | _ => 0) =
    P.list rid j ((s.parties.table ∅ C' P).deal rid, priv j) := rfl
theorem starts_on {x : G.Name} {σ : G.H → G.Dg} (hx : X x = some ⟨P, σ⟩) {u : T} (ho : o (.name x) u = .pure (rid, u))
    (hn : ∀ j, s.salts.newest j = some (σ j) ∧ s.salts.count j = n) (hg : ∀ j ρ w, (P.given j s.store (s.memory j) ρ w).isSome) :
    ∀ r ∈ (lawWith (hostOn o C' X) (all fun j => call (R := Call.Ans G) (Call.start j x (priv j))) (s, u)).support,
      let F := fixedOf C' P B fix priv s rid
      (r.2.2 = u ∧ r.2.1.parties.hid = s.parties.hid ∧ r.2.1.parties.known = s.parties.known ∧ r.2.1.store = s.store ∧ r.2.1.memory = s.memory ∧
        r.2.1.salts.count = s.salts.count) ∧ (∀ j, r.1 j = some (rid, F.msgs (opening rid) j)) ∧ Fixed.On C' n F (opening rid) r.2.1 := by
  intro r hr F
  obtain ⟨q, p⟩ := all_inv (Q := fun v : G.Real × T => v.2 = u ∧ v.1.parties.hid = s.parties.hid ∧ v.1.parties.known = s.parties.known ∧ v.1.store = s.store ∧
      v.1.memory = s.memory ∧ v.1.salts.count = s.salts.count) (pre := fun j (v : G.Real × T) => v.1.salts.newest j = some (σ j))
    (post := fun j (b : Option (G.Dg × G.Sent)) (v : G.Real × T) => b = some (rid, F.msgs (opening rid) j) ∧
      v.1.parties.runs j n = .live (F.live (opening rid) j)) (by
      rintro j ⟨v, T'⟩ ⟨rfl, q0, q1, q2, q3, q4⟩ a r hr
      simp only at q0 q1 q2 q3 q4 a
      have t : v.parties.table ∅ C' P = s.parties.table ∅ C' P := by simp only [Parties.table, q0, q1]
      rw [lawWith_call, hostOn_start hx a (by rw [q2, q3]; exact hg j), ho, PMF.pure_map, PMF.mem_support_pure_iff] at hr
      subst hr
      refine ⟨⟨rfl, q0, q1, q2, q3, q4⟩, ⟨by simp only [t, q2, q3]; rfl, by simp only [q4, (hn j).2, put_self, q2, q3]; rfl⟩, fun l hl => ?_⟩
      simp [Salts.spend, put_ne _ hl, hl]) (s := (s, u)) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ (fun j => (hn j).1) r hr
  exact ⟨q, fun j => (p j).1, by simp only [Parties.table, q.2.1, q.2.2.1]; rfl, fun j => (p j).2⟩

/-- Some hidden streams give the start w, with words that vanish on C'. -/
theorem exists_streams (ok : G.Ok) (g : P.Good) (sh : P.Shifts C') (hC : #C' = G.f) (rid : G.Dg) (z : fix rid 0 = 0) {t mem w} (hw : Starts P t mem 0 w) :
    ∃ u : G.Streams, (∀ k, ¬ Disjoint (G.members k) C' → u k = 0) ∧ ∀ s : G.Real, s.store = t → s.memory = mem → (s.parties.table ∅ C' P).deal rid = u →
      let F := fixedOf C' P C' fix 0 s rid
      F.Match w ∧ ∀ ρ x, P.Drafted x → ∀ j ∈ C', F.word ρ x j = 0 := by
  obtain ⟨d, d0, dw, dp, db⟩ := exists_words ok g hC hw
  obtain ⟨u, u0, hu⟩ := sh rid d 0 (fun j hj => ⟨d0 j hj, rfl⟩) dw
  refine ⟨u, u0, fun s e₁ e₂ e₃ => ?_⟩
  intro F
  have c : F.c = 0 := by
    simp only [F, fixedOf, e₃]
    rw [← z]; exact congrArg (fix rid) (funext fun l => (hu l).1)
  have wd (ρ) (x : G.Held ρ) (hx : P.Drafted x) : F.word ρ x = fun j => (d j).1 ρ x := funext fun j => by
    simp only [Fixed.word, c, Pi.zero_apply, sub_zero, Fixed.drafts]
    simp only [F, fixedOf, e₃]
    exact ((hu j).2 ρ).1 x hx
  refine ⟨⟨fun ρ x hx => ?_, fun ρ x y e => ?_, fun ρ x hx => ?_, fun ρ l hl nf a => ?_⟩, fun ρ x hx j hj => by rw [wd ρ x hx]; simp [d0 j hj]⟩
  · have := hw ρ x
    subst e₁ e₂
    rcases hx with ⟨l, e⟩ | ⟨_, _, _, _, e⟩ <;> (replace e : P.role ρ x = _ := e; rw [e] at this; exact this)
  · have := hw ρ x
    replace e : P.role ρ x = _ := e
    rwa [e] at this
  · rw [wd ρ _ ⟨hx, nofun, nofun⟩]; exact dp ρ x hx
  · rw [wd ρ (.seed l) ⟨by simp [Program.slice, isSome_of_liftRound (P := P) hl], nofun, nofun⟩]; exact db ρ l nf a
end LargeTables.Setting
