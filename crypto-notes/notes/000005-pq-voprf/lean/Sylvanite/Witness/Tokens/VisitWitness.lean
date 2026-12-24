import Sylvanite.Proof.Math.Tokens.Ends
import Sylvanite.Proof.Impl.Tokens.Visit
import Sylvanite.Proof.Impl.Tokens.DirKeys
/-! Settings that agree exist for every type and key. -/
open Aeneas Aeneas.Std sylvanite_tokens
namespace Sylvanite.Impl.Tok.Visit
open Sylvanite.Tok Sylvanite.Tok.Visit Sylvanite.Tok.Client Cl

def vec {α} (l : List α) (h : l.length ≤ 65535 := by decide) : alloc.vec.Vec α := .from l (by scalar_tac)

def size (n : ℕ) (h : n < 2 ^ 32) : Usize :=
  .ofNatCore n (by rcases System.Platform.numBits_eq with e | e <;> simp [e] <;> omega)

def row (k : Kind) (h : k ∈ kinds) : kind.Kind :=
  have b := kinds_bounds k h
  ⟨.ofNatCore k.value b.1, size k.outputs (by omega), k.tagged, size k.keyLen (by omega), size k.maxPublicKey (by omega),
    size k.minRequest (by revert k; decide), size k.maxRequest (by omega), size k.response (by omega)⟩

def entry (k : Kind) (h : k ∈ kinds) (ref : Bytes) : directory.Entry :=
  ⟨(row k h).value, (toVec ref).getD (.new _), 0#u64, 100#u64⟩

def list (k : Kind) (ref : Bytes) : Directory := ⟨[], [⟨k.value, ref, 0, 100⟩]⟩

def scene (k : Kind) (h : k ∈ kinds) (sealed : Bool) (ref : Bytes) : Scene where
  cfg := ⟨row k h, vec [105#u8], vec [98#u8], vec [117#u8], vec [], none,
    vec [⟨vec [111#u8], if k.tagged then vec [0#u8, 0#u8] else vec []⟩] (by simp), 1#usize, 10#u64, 10#u64, 1#usize, sealed⟩
  list := (toVec (be 8 0 ++ (list k ref).json)).getD (.new _)
  cell := 0#u8
  secret := .repeat _ 0#u8
  site := ⟨row k h, vec [105#u8], vec [111#u8], vec [entry k h ref] (by simp), vec [vec [0#u8, 0#u8]], 0#u64, .repeat _ 0#u8⟩
  host := (vec [111#u8]).deref
  allowed := (vec [vec [0#u8, 0#u8]]).deref
  now := 5#u64
  later := 15#u64

theorem agree {O} [Hashing O] (k h sealed ref) (w : Entry.WF ⟨k.value, ref, 0, 1⟩) : Agree (scene k h sealed ref) k ref := by
  have kv : kindV (row k h) = k := rfl
  have l : ref.length ≤ Usize.max := by
    obtain ⟨⟨x, a, b⟩, -⟩ := w
    have := kinds_bounds x ((kind_iff _ _).1 a).1
    dsimp only at b; scalar_tac
  have r : bytesV (entry k h ref).key.val = ref := by
    simp [entry, toVec, dif_pos l, bytesV, Function.comp_def]
  have ev : entryV (entry k h ref) = ⟨k.value, ref, 0, 100⟩ := by rw [entryV, r]; rfl
  have wf : Entry.WF ⟨k.value, ref, 0, 100⟩ := ⟨w.1, w.2.1, by simp, by simp⟩
  have ex : IsExtensions [0, 0] := ⟨[], by simp, by simp, by decide, by simp⟩
  have jl : (list k ref).json.length ≤ 65528 := by
    obtain ⟨⟨x, a, b⟩, -⟩ := w
    have := kinds_bounds x ((kind_iff _ _).1 a).1
    have d : ∀ n < 2 ^ 64, (decimal n).length ≤ 20 := fun n h => length_decimal h
    have := d k.value (by have := (kinds_bounds k h).1; omega)
    have := d 0 (by simp)
    have := d 100 (by simp)
    dsimp only at b
    simp [list, Directory.json, Entry.json, escape, List.intercalate, length_b64, ascii] at *; omega
  have lv : bytesV (scene k h sealed ref).list.deref.val = be 8 0 ++ (list k ref).json := by
    simp only [scene, toVec, dif_pos (show (be 8 0 ++ (list k ref).json).length ≤ Usize.max by simp; scalar_tac)]
    simp [bytesV, Function.comp_def]
  have ll : (scene k h sealed ref).list.length ≤ 65536 := by
    have := congrArg List.length lv
    simp [bytesV] at this; simp; omega
  obtain ⟨d, e1, cv⟩ : ∃ d, machine.list (scene k h sealed ref).cfg (scene k h sealed ref).list.deref 5#u64 = .ok (.Ok d) ∧
      consV d = ⟨list k ref, 0⟩ := by
    obtain ⟨r, e, g⟩ := WP.spec_imp_exists (c_list (scene k h sealed ref).cfg (scene k h sealed ref).list.deref 5#u64)
    have s : Dir.shipped (list k ref) 10 = some ⟨list k ref, 0⟩ := by
      simp [list, Dir.shipped, Dir.accept, Dir.spaced, Dir.Apart, Dir.lasting, Dir.lingers, Dir.Ordered, Dir.maxKeys,
        Dir.together, Entry.ValidAt]
    rw [lv, list_dated (by decide) (by show 5 ≤ min (0 + 10) top; decide)] at g
    simp only [readDirectory_json (d := list k ref) ⟨by simp [list], by simp [list], by simpa [list] using wf⟩ (jl.trans (by decide)),
      Option.elim, show (scene k h sealed ref).cfg.window.val = 10 from rfl, s] at g
    rcases r with d | _
    · exact ⟨d, e, Except.ok.inj g⟩
    · cases g
  have hc : ConfigOk (cfgV (scene k h sealed ref).cfg) := by
    refine ⟨h, ?a, ?a1, ?a2, ?a3, ?a4, ?a5, ⟨?a6, ?_⟩, ?a7, ?a8, ?a9⟩
    case a | a1 | a2 | a3 | a4 | a5 | a6 | a7 | a8 | a9 => simp [cfgV, scene, vec, bytesV]
    cases t : k.tagged <;> simp [cfgV, scene, vec, bytesV, cellV, kv, t]
    exact ex
  have ow : (originV (scene k h sealed ref).site).WF := by
    refine ⟨⟨(kinds_bounds k h).1, ?_⟩, ?_, ?_, ?_, fun m => ?_⟩
    · change IsName [105] ∧ 1 < _ ∧ _ ∧ (_ ∨ ∀ s ∈ names [111], IsName s) ∧ 1 < _
      unfold IsName; exact ⟨by decide, by decide, .inl rfl, .inr (by decide), by decide⟩
    · intro x hx
      obtain rfl : x = [0, 0] := by simpa [originV, scene, listV, vec, bytesV] using hx
      exact ex
    · simpa [originV, scene, entriesV, vec, ev] using wf
    · simp [originV, scene, entriesV, vec, Dir.repeats, Dir.Apart]
    · simp [originV, keyed, Hash.bytes, Fips202.bytesOfLane]
  refine ⟨⟨config_ok_complete _ hc, rfl⟩, ⟨?_, rfl, rfl⟩, ⟨d, entry k h ref, vec [117#u8], 0#u64,
    rfl, by simp [scene], by simp [scene], by simp [scene, entry], by simp [scene], ll, e1, ?_, rfl, r, ?_⟩,
    ⟨rfl, ?_, ⟨vec [111#u8], ?_, by simp [vec]⟩, nofun⟩, ⟨_, rfl, rfl, ?_⟩, fun t => ?_, by simp [scene], .inr rfl⟩
  · obtain ⟨b, e, g⟩ := WP.spec_imp_exists (origin_ok_spec (scene k h sealed ref).site)
    rw [e, g.2 ow]
  · obtain ⟨b, e, g⟩ := WP.spec_imp_exists (c_current d (row k h).value 0#u64)
    rw [cv] at g
    refine e.trans (congrArg _ (Option.map_injective entryV_inj (g.trans ?_)))
    rw [Option.map_some, ev]
    simp [list, Dir.current, Dir.valid, Dir.newer, Entry.ValidAt, show (row k h).value.val = k.value from rfl]
  · obtain ⟨b, e, g⟩ := WP.spec_imp_exists (request_url_spec _ hc d.listed.uri.deref)
    rcases b with b | _
    · rw [show b = vec [117#u8] from vV_inj' (Except.ok.inj g)] at e; exact e
    · cases g
  · obtain ⟨b, e, g⟩ := WP.spec_imp_exists (c_allows (vec [111#u8]).deref (vec [111#u8]).deref (by simp [vec]))
    exact e.trans (congrArg _ (g.2 (.inr ⟨[111], by decide, by decide⟩)))
  · obtain ⟨b, e, g⟩ := WP.spec_imp_exists (bare_spec (vec [111#u8]).deref)
    rw [show b = vec [111#u8] from vV_inj' (g.trans (by decide))] at e; exact e
  · cases t : k.tagged <;> simp [Scene.ext, scene, row, t, vec, bytesV]
  · have : (scene k h sealed ref).ext = [0, 0] := by
      simp [Scene.ext, scene, row, t, vec, bytesV]
    rw [this]; simp [scene, vec, bytesV, alloc.vec.Vec.deref]

end Sylvanite.Impl.Tok.Visit
