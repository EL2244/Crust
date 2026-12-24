import Sylvanite.Proof.Impl.Tokens.DeskRealRel
import Sylvanite.Proof.Impl.Tokens.ClientWitness
/-! The translated code opens objects at the default settings of every type. -/
open Aeneas Aeneas.Std sylvanite_tokens
namespace Sylvanite.Tok.Desk
open Final hiding Bytes
open Impl Impl.Tok Impl.Tok.Cl Impl.Tok.Cl.Wit Engine Gate Tok.Ind

/-- One cell (with the empty list of extensions for V192T), one request, a week's window, a day, eight failures, and a URL for requests. -/
def usual (v : U16) (sealed : Bool) : accept.Config :=
  { cfg with
    kind := { cfg.kind with value := v }, cells := vec [⟨vec [111#u8], if v = 0x5304#u16 then vec [0#u8, 0#u8] else vec []⟩] (by simp)
    window := 604800#u64, period := 86400#u64, failures := 8#usize, sealed }

theorem usual_admitted {k} (hk : k ∈ kinds) (v : U16) (e : v.val = k.value) (s) :
    (admitted (UScalar.cast .U8 v) k (usual v s)).isSome := by
  obtain ⟨r, er, q⟩ := WP.spec_imp_exists (kind_spec v)
  obtain ⟨x, rfl, hx⟩ := Option.map_eq_some_iff.1 (q.symm.trans ((kind_iff _ _).2 ⟨hk, e.symm⟩))
  have ok : accept.config_ok { usual v s with kind := x } = .ok true := config_ok_complete _ (by
    have : v = 0x5303#u16 ∧ k.tagged = false ∨ v = 0x5304#u16 ∧ k.tagged = true ∨ v = 0x5305#u16 ∧ k.tagged = false := by
      simp only [kinds, List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl <;> simp [UScalar.eq_equiv, e]
    refine ⟨show kindV x ∈ kinds from hx ▸ hk, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rcases this with ⟨rfl, t⟩ | ⟨rfl, t⟩ | ⟨rfl, t⟩ <;>
      simp [cfgV, hx, t, usual, cfg, cellV, vec, bytesV] <;> exact ⟨[], by simp, by simp, by decide, by simp⟩)
  have w : val (kind.kind (usual v s).kind.value) = some (some x) := by simp [usual, er, val]
  rw [admitted, w, Option.join_some, Option.bind_some, if_pos ⟨rfl, by simp [ok, val], hx⟩]; rfl

theorem usual_opened {T K St Sk E} (I : sylvanite_core.scheme.Scheme T K St Sk E) [sylvanite_core.Hasher] [Secrets] {k} (hk : k ∈ kinds)
    (v : U16) (e : v.val = k.value) (s no op site) (h : op ∈ [0#u8, 1#u8, 3#u8]) :
    (opened k I (UScalar.cast .U8 v) (usual v s) no op site).isSome := by
  obtain ⟨b, eb, rb⟩ := WP.spec_imp_exists (roomy_spec (usual v s))
  obtain rfl : b = true := rb.2 (by simp [usual, cfg, vec])
  obtain ⟨m, -, em⟩ := made_eq (I := I) (code := UScalar.cast .U8 v) k (usual v s) (secret (usual v s) no)
  rw [opened_eq, if_pos ⟨by simp [eb, val], h⟩, em]
  simpa using usual_admitted hk v e s

theorem usual_fits (v s) (lead : Fin 3001) : Fits ⟨1, 8, 0, 1, 3600⟩ 3000 86400 (fun c => c.window.val = 604800) 0 (usual v s) lead :=
  ⟨by decide, by simp [usual], rfl, by omega, by
    have : (completed (usual v s)).cells = (usual v s).cells := by unfold completed; cases (val _ : Option (Option _)).join <;> rfl
    have l : (Visits.heads (usual v s)).length = 1 := by simp only [Visits.heads, cfgV, List.length_map, this]; rfl
    obtain ⟨x, e⟩ := List.length_eq_one_iff.1 l
    exact e ▸ List.nodup_singleton x, rfl⟩

end Sylvanite.Tok.Desk
