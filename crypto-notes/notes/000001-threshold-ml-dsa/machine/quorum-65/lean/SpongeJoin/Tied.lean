import SpongeJoin.Box
import Moulin.JTied
import Sponge.OKemFacts
/-! The oracle read from Ω, E and a table is tied to the specification and to the oracle of ML-KEM. -/
namespace Threshold.Moulin.Ora
open Skel E2E E2E.RO Fields MM Spec Classical

variable (Ω : Pt → Big) {E : Env} {τ : Tbl}
theorem known_tpt {pad : Orc.Pad} {p : XQ} (h : (Orc.known E pad p).isSome) : TPt p ↔ p.1 = .shake128 := by
  rcases (Orc.known_iff E pad p).1 h with a | a
  · obtain ⟨ρ, -, a⟩ := List.mem_flatMap.1 a
    obtain ⟨n, hn, a1, a2, a3⟩ := Orc.mem_ptsA.1 a
    refine ⟨fun _ => a1, fun _ => ⟨?_, .inl ⟨a1, by rw [a2, List.length_append, Orc.rhoBytes_len]; simp, a3⟩⟩⟩
    rw [a2]
    intro x hx
    rcases List.mem_append.1 hx with m | m
    · obtain ⟨_, -, rfl⟩ := List.mem_map.1 m
      exact Nat.mod_lt _ (by decide)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at m
      omega
  · obtain ⟨c, -, a⟩ := List.mem_flatMap.1 a
    obtain ⟨d, x, i⟩ := p
    obtain ⟨rfl, rfl, -⟩ := Orc.mem_pts.1 a
    refine ⟨fun t => ?_, nofun⟩
    rcases t.2 with t | t
    · exact t.1
    · exact absurd t.2.1 (by simp [bytesOf])
theorem oracle_eq {pad : Orc.Pad} (h : plantT E pad τ = τ) : oracleOf Ω E τ =
    fun p => (Orc.answer id E pad p).elim id fun z => if TPt z then τ z else (route z).2 (Ω (route z).1) := by
  funext p
  unfold oracleOf answerT Orc.answer
  cases k : Orc.known E pad p with
  | none =>
    have k' : Orc.known E (fun _ => []) p = none := Option.not_isSome_iff_eq_none.1 fun s =>
      absurd ((Orc.known_iff E pad p).2 ((Orc.known_iff E _ p).1 s)) (by rw [k]; decide)
    rw [k']
    show _ = if TPt p then τ p else _
    split <;> rfl
  | some y =>
    have t := known_tpt (E := E) (pad := pad) (p := p) (by rw [k]; rfl)
    split
    · next c => rw [← h, plantT, if_pos (t.1 c), k]; rfl
    · next c =>
      obtain ⟨d, x, i⟩ := p
      cases d with
      | shake128 => exact absurd (t.2 rfl) c
      | shake256 => rw [show Orc.known E (fun _ => []) (.shake256, x, i) = some y from k]; rfl
      | cshake => cases k
theorem oracle_c (pad : Orc.Pad) (x : Bytes) (i : Nat) : oracleOf Ω E τ (.cshake, x, i) = Moulin.oracleOf Ω E pad (.cshake, x, i) := by
  rw [oracleOf, answerT, if_neg fun t => t.2.elim nofun nofun]; rfl
theorem oracle_h (E : Env) (τ : Tbl) {x : Bytes} (h : x.length ≠ 48) : oracleOf Ω E τ (.shake256, x, 0) = (Ω (.h x)).y := by
  rw [oracleOf, answerT, if_neg fun t => t.2.elim nofun nofun]
  exact Moulin.oracle_h Ω E _ h
theorem gives_askE (E : Env) (pad : Tbl) (p : XQ) : Gives Ω (askE E pad p) (oracleOf Ω E pad p) := by
  unfold askE oracleOf
  cases answerT E pad p <;> exact rfl
variable [Kit]
theorem near (hp : Tuned Ω E τ) : Near (oracleOf Ω E τ) := fun p h => by
  rw [hp.2, kor]
  split
  · next c =>
    obtain ⟨d, x, i⟩ := p
    obtain ⟨rfl, rfl, -, l⟩ := c
    exact oracle_h Ω E τ (by dsimp only at l; omega)
  · next c => rw [oracleOf, answerT, if_pos (h.resolve_left c)]; rfl
attribute [local irreducible] Fips.matA Fips.challenge Pf.matA Pf.sib Gives in
theorem tied (hE : envLaw.Supp E) (hp : Tuned Ω E τ) : Tied (oracleOf Ω E τ) (opsOf Ω E) := by
  obtain ⟨pad, g, e⟩ := hp.1
  have T := Moulin.tied Ω hE g
  refine ⟨fun x hx => oracle_h Ω E τ hx, fun ρ => ?_, fun c => ?_, fun c b t h hu hb ht => ?_, fun c n h hu => ?_, fun c n h hu => ?_,
    fun c n k h hu => ?_⟩
  · rw [oracle_eq Ω e]; exact (Prog.gives_matA _ _).unique (Orc.gives_of_tr _ (Orc.tr_matA id hE g ρ))
  · rw [oracle_eq Ω e]; exact (Prog.gives_challenge _ _).unique (Orc.gives_of_tr _ (Orc.tr_challenge id E pad c))
  · rw [oracle_c Ω pad]; exact T.bytes c b t h hu hb ht
  · rw [oracle_c Ω pad]; exact T.modP c n h hu
  · rw [oracle_c Ω pad]; exact T.modQ c n h hu
  · rw [oracle_c Ω pad]; exact T.gauss c n k h hu
end Threshold.Moulin.Ora
