import OneRound.Split

/-! A protocol as a `Split`, for a set `S` of servers and its complement. -/

open scoped BigOperators Classical
open Finset

namespace OneRound

variable {X : Type} {Y : X → Type} {Server D K : Type} [Fintype Server]

/-- A function on the servers is a function on `S` and one on the complement. -/
noncomputable def halves (S : Finset Server) (α : Type) : (Server → α) ≃ (S → α) × (↥Sᶜ → α) where
  toFun r := (fun k => r k, fun k => r k)
  invFun r k := if h : k ∈ S then r.1 ⟨k, h⟩ else r.2 ⟨k, mem_compl.2 h⟩
  left_inv r := by ext k; simp
  right_inv r := Prod.ext (by ext k; simp) (by ext k; simp [mem_compl.1 k.2])

namespace Protocol

variable (P : Protocol Y Server D K) (S : Finset Server)

/-- The replies of the servers in `S`. -/
noncomputable def serveAll (st : S → P.State) (m : S → P.Msg) (c : S → P.Coins) : Alg Y (S → P.Reply) :=
  .pi fun k => P.serve k (st k) (m k) (c k)

noncomputable def split : Split Y D K P.Pub P.Coins (S → P.Coins) (↥Sᶜ → P.Coins) where
  U := K × P.Pub × (Server → P.State)
  V := (Server → P.Msg) × P.Mem
  M₁ := S → P.Msg
  R₁ := S → P.Reply
  St₂ := ↥Sᶜ → P.State
  setup := P.setup
  key u := u.1
  pub u := u.2.1
  st₂ u k := u.2.2 k
  first := P.first
  msg₁ v k := v.1 k
  part₁ u := P.serveAll S fun k => u.2.2 k
  rest st v r₁ c := (P.serveAll Sᶜ st (fun k => v.1 k) c).bind fun r₂ => P.finish v.2 ((halves S _).symm (r₁, r₂))

variable {P} {q : ℕ}

theorem serveAll_queries {s : Server → ℕ} (hs : ∀ k st m r, (P.serve k st m r).Queries (s k)) (st m c) :
    (P.serveAll S st m c).Queries (∑ k, s k) :=
  (Alg.Queries.pi fun k : S => hs k _ _ _).mono <| by
    rw [sum_coe_sort S s]
    exact sum_le_sum_of_subset (subset_univ S)

theorem Queries.serveAll (hq : P.Queries q) (st m c) : (P.serveAll S st m c).Queries q := by
  obtain ⟨a, b, c, s, h, -, -, -, hs⟩ := hq
  exact (serveAll_queries S hs ..).mono (by omega)

theorem Queries.finish (hq : P.Queries q) (mem replies) : (P.finish mem replies).Queries q := by
  obtain ⟨a, b, c, s, h, -, -, hc, -⟩ := hq
  exact (hc ..).mono (by omega)

theorem Queries.split (hq : P.Queries q) : (P.split S).Queries q := by
  have part₁ := hq.serveAll S
  obtain ⟨a, b, c, s, h, ha, hb, hc, hs⟩ := hq
  exact ⟨fun _ _ => (ha ..).mono (by omega), fun _ _ _ => (hb ..).mono (by omega), fun _ _ _ => part₁ ..,
    fun _ _ _ _ => ((serveAll_queries Sᶜ hs ..).bind fun _ => hc ..).mono (by omega)⟩

theorem Pr_split_recovers [Fintype X] [∀ x, Fintype (Y x)] (pw : D) : Pr ((P.split S).Recovers pw) = Pr (P.Recovers pw) := by
  rw [← Pr_equiv ((Equiv.refl _).prodCongr ((Equiv.refl _).prodCongr ((Equiv.refl _).prodCongr (halves S P.Coins))))]
  congr with ⟨O, rs, rc, r⟩
  have (f : Server → P.Reply) : (halves S _).symm (fun k => f k, fun k => f k) = f := (halves S _).symm_apply_apply f
  simp only [Split.Recovers, Recovers, split, serveAll, Alg.run_bind, Alg.run_pi]
  rw [← this fun k => (P.serve k _ _ (r k)).run O]
  rfl

end Protocol
end OneRound
