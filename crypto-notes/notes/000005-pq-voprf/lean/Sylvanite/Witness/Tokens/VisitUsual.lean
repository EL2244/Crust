import Sylvanite.Witness.Tokens.VisitWitness
/-! Settings that agree exist at the defaults: a window of a week, a period of a day, eight failures, and the address for requests
taken from the list. The key lasts four weeks. -/
open Aeneas Aeneas.Std sylvanite_tokens
set_option maxRecDepth 8000
namespace Sylvanite.Impl.Tok.Visit.Usual
open Sylvanite.Tok Sylvanite.Tok.Visit Sylvanite.Tok.Client Cl

def entry (k : Kind) (h : k ∈ kinds) (ref : Bytes) : directory.Entry :=
  ⟨(row k h).value, (toVec ref).getD (.new _), 0#u64, 2419200#u64⟩

def list (k : Kind) (ref : Bytes) : Directory := ⟨[47, 114], [⟨k.value, ref, 0, 2419200⟩]⟩

def scene (k : Kind) (h : k ∈ kinds) (sealed : Bool) (ref : Bytes) : Scene where
  cfg := ⟨row k h, vec [105#u8], vec [98#u8], vec [], vec [], none,
    vec [⟨vec [111#u8], if k.tagged then vec [0#u8, 0#u8] else vec []⟩] (by simp), 1#usize, 604800#u64, 86400#u64, 8#usize, sealed⟩
  list := (toVec (be 8 0 ++ (list k ref).json)).getD (.new _)
  cell := 0#u8
  secret := .repeat _ 0#u8
  site := ⟨row k h, vec [105#u8], vec [111#u8], vec [entry k h ref] (by simp), vec [vec [0#u8, 0#u8]], 0#u64, .repeat _ 0#u8⟩
  host := (vec [111#u8]).deref
  allowed := (vec [vec [0#u8, 0#u8]]).deref
  now := 43200#u64
  later := 129600#u64

theorem agree {O} [Hashing O] (k h sealed ref) (w : Entry.WF ⟨k.value, ref, 0, 1⟩) : Agree (scene k h sealed ref) k ref ∧
    (scene k h sealed ref).cfg.window = 604800#u64 ∧ (scene k h sealed ref).cfg.period = 86400#u64 ∧ (scene k h sealed ref).cfg.failures = 8#usize ∧
    (scene k h sealed ref).cfg.request_url.val = [] := by
  refine ⟨?_, rfl, rfl, rfl, by simp [scene, vec]⟩
  have kv : kindV (row k h) = k := rfl
  have l : ref.length ≤ Usize.max := by
    obtain ⟨⟨x, a, b⟩, -⟩ := w
    have := kinds_bounds x ((kind_iff _ _).1 a).1
    dsimp only at b; scalar_tac
  have r : bytesV (entry k h ref).key.val = ref := by
    simp [entry, toVec, dif_pos l, bytesV, Function.comp_def]
  have ev : entryV (entry k h ref) = ⟨k.value, ref, 0, 2419200⟩ := by rw [entryV, r]; rfl
  have wf : Entry.WF ⟨k.value, ref, 0, 2419200⟩ := ⟨w.1, w.2.1, by simp, by simp⟩
  have ex : IsExtensions [0, 0] := ⟨[], by simp, by simp, by decide, by simp⟩
  have jl : (list k ref).json.length ≤ 65528 := by
    obtain ⟨⟨x, a, b⟩, -⟩ := w
    have := kinds_bounds x ((kind_iff _ _).1 a).1
    have d : ∀ n < 2 ^ 64, (decimal n).length ≤ 20 := fun n h => length_decimal h
    have := d k.value (by have := (kinds_bounds k h).1; omega)
    have := d 0 (by simp)
    have := d 2419200 (by simp)
    dsimp only at b
    simp [list, Directory.json, Entry.json, escape, List.intercalate, length_b64, ascii] at *; omega
  have lv : bytesV (scene k h sealed ref).list.deref.val = be 8 0 ++ (list k ref).json := by
    simp only [scene, toVec, dif_pos (show (be 8 0 ++ (list k ref).json).length ≤ Usize.max by simp; scalar_tac)]
    simp [bytesV, Function.comp_def]
  have ll : (scene k h sealed ref).list.length ≤ 65536 := by
    have := congrArg List.length lv
    simp [bytesV] at this; simp; omega
  obtain ⟨d, e1, cv⟩ : ∃ d, machine.list (scene k h sealed ref).cfg (scene k h sealed ref).list.deref 43200#u64 = .ok (.Ok d) ∧
      consV d = ⟨list k ref, 0⟩ := by
    obtain ⟨r, e, g⟩ := WP.spec_imp_exists (c_list (scene k h sealed ref).cfg (scene k h sealed ref).list.deref 43200#u64)
    have s : Dir.shipped (list k ref) 604800 = some ⟨list k ref, 0⟩ := by
      simp [list, Dir.shipped, Dir.accept, Dir.spaced, Dir.Apart, Dir.lasting, Dir.lingers, Dir.Ordered, Dir.maxKeys,
        Dir.together, Entry.ValidAt]
    rw [lv, show (scene k h sealed ref).cfg.window.val = 604800 from rfl, show (43200#u64 : U64).val = 43200 from rfl,
      list_dated (by decide) (Nat.le_min.2 ⟨by decide, by decide⟩)] at g
    rw [readDirectory_json (d := list k ref) ⟨by simp [list], by simp [list], by simpa [list] using wf⟩ (jl.trans (by decide)),
      Option.elim_some, s] at g
    rcases r with d | _
    · exact ⟨d, e, Except.ok.inj g⟩
    · cases g
  have hc : ConfigOk (cfgV (scene k h sealed ref).cfg) := by
    refine ⟨h, ?a0, ?a1, ?a2, ?a3, ?a4, ?a5, ⟨?a6, ?_⟩, ?a7, ?a8, ?a9⟩
    case a0 | a1 | a2 | a3 | a4 | a5 | a6 | a7 | a8 | a9 => simp [cfgV, scene, vec, bytesV]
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
  refine ⟨⟨config_ok_complete _ hc, rfl⟩, ⟨?_, rfl, rfl⟩, ⟨d, entry k h ref, vec [98#u8, 47#u8, 114#u8], 0#u64,
    by simp [scene], by simp [scene], by simp [scene], by simp [scene, entry], by simp [scene], ll, e1, ?_, rfl, r, ?_⟩,
    ⟨rfl, ?_, ⟨vec [111#u8], ?_, by simp [vec]⟩, nofun⟩, ⟨_, rfl, rfl, ?_⟩, fun t => ?_, by simp [scene], .inr rfl⟩
  · obtain ⟨b, e, g⟩ := WP.spec_imp_exists (origin_ok_spec (scene k h sealed ref).site)
    rw [e, g.2 ow]
  · obtain ⟨b, e, g⟩ := WP.spec_imp_exists (c_current d (row k h).value 0#u64)
    rw [cv] at g
    refine e.trans (congrArg _ (Option.map_injective entryV_inj (g.trans ?_)))
    rw [Option.map_some, ev]
    simp [list, Dir.current, Dir.valid, Dir.newer, Entry.ValidAt, show (row k h).value.val = k.value from rfl]
  · obtain ⟨b, e, g⟩ := WP.spec_imp_exists (request_url_spec _ hc d.listed.uri.deref)
    have u : bytesV d.listed.uri.deref.val = [47, 114] := by
      rw [deref_val']; exact congrArg (·.listed.uri) cv
    replace g := g.trans (show _ = .ok [98, 47, 114] by
      rw [u]; simp [requestUrl, cfgV, scene, vec, bytesV])
    rcases b with b | _
    · rw [show b = vec [98#u8, 47#u8, 114#u8] from vV_inj' ((Except.ok.inj g).trans (by decide))] at e; exact e
    · cases g
  · obtain ⟨b, e, g⟩ := WP.spec_imp_exists (c_allows (vec [111#u8]).deref (vec [111#u8]).deref (by simp [vec]))
    exact e.trans (congrArg _ (g.2 (.inr ⟨[111], by decide, by decide⟩)))
  · obtain ⟨b, e, g⟩ := WP.spec_imp_exists (bare_spec (vec [111#u8]).deref)
    rw [show b = vec [111#u8] from vV_inj' (g.trans (by decide))] at e; exact e
  · cases t : k.tagged <;> simp [Scene.ext, scene, row, t, vec, bytesV]
  · have : (scene k h sealed ref).ext = [0, 0] := by
      simp [Scene.ext, scene, row, t, vec, bytesV]
    rw [this]; simp [scene, vec, bytesV, alloc.vec.Vec.deref]

end Sylvanite.Impl.Tok.Visit.Usual
