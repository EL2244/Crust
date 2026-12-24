import Refine.ChainRelay.Main
import Refine.ChainRelay.Witness.Statement
/-! # The witnesses and the control -/
namespace Refine.ChainRelay.Witness
open Aeneas Aeneas.Std Aeneas.Std.WP Result chain_relay Spec core.time.Duration

def slice (l : Bytes) : Slice U8 := .from (l.take (2 ^ 32 - 1)) ((List.length_take_le ..).trans Rust.usize_big)
def word (x : ℕ) : U32 := ⟨BitVec.ofNat 32 x⟩
def call : Event → Call
  | .broadcast t m => .broadcast (capped t) (slice m)
  | .vote t p m => .vote (capped t) (word p) (slice m)
  | .receive t p m => .receive (capped t) (word p) (slice m)
  | .block t p b => .block (capped t) (word p) b
  | .unplayed t p m => .unplayed (capped t) (word p) (slice m)
  | .tick t => .tick (capped t)
  | .counts => .counts
instance (e : Event) : Decidable e.Small := by cases e <;> unfold Event.Small <;> infer_instance
deriving instance DecidableEq for Event

theorem played (hw : System.Platform.numBits = 64) (hash : Bytes → Bytes) (hl : ∀ x, (hash x).length = 32) (me : ℕ)
    (hme : me < 4) (events : List Event) (small : ∀ e ∈ events, e.Small) (e : events.map (fun x => (call x).event) = events)
    (slow : Bool := false) : Played (conf hash me slow) events (run (conf hash me slow) events).2 := by
  have big := @Rust.usize_big
  let _ : Ext := ⟨fun _ p => ok p⟩
  have w : Within := fun _ p => (spec_ok p).2 rfl
  let HI : ext.Hash Unit := ⟨ok 32#usize, fun parts => ok (.from (hash (parts.val.map (·.val)).flatten) (by rw [hl]; omega))⟩
  let x : layout.Lists := ⟨0#usize, 2#usize, 0#usize, 8#usize, 0#usize⟩
  have ly := (layouts_hold hw).1 x 4#usize (by simp) (by simp) (by simp [x]) (by simp [x]) (by simp [x]) (by simp [x])
    (by simp [x]) (by simp [x])
  have fixed : Fixed layout.Lists.Insts.Chain_relayLayoutLayout HI (conf hash me slow)
      ⟨capped (25 * 10 ^ 6), capped (10 ^ 8), capped (2 * 10 ^ 8), capped (2 * 10 ^ 9), 16#usize, 64#usize,
        some (⟨2#u32, by decide⟩ : core.num.niche_types.NonZeroU32Inner),
        if slow then some (⟨1000#u64, by decide⟩ : core.num.niche_types.NonZeroU64Inner) else none, 32#usize, 16#usize, 4#usize, true⟩
      x 1#u64 4#usize (some (word me)) 2#usize (Array.repeat 32#usize (byte me)) :=
    ⟨hw, ⟨by simp [conf], by simp [conf], hl, ly.2.1, by simp [conf]⟩, ⟨_, ly.1, ly.2.2.2.symm⟩,
      ⟨(spec_ok _).2 rfl, fun _ => (spec_ok _).2 (by simp [conf])⟩, by
        cases slow <;> simp [conf, toSettings, most] <;> first | exact ⟨_, rfl, rfl⟩ | exact ⟨⟨_, rfl, rfl⟩, _, rfl, rfl⟩, rfl, rfl,
      by simp [conf, word, Rust.u32_mk_val me (by omega)], rfl, by simp [conf]⟩
  have e' : (events.map call).map (·.event) = events := by rw [List.map_map]; exact e
  have run := runs w _ HI (conf hash me slow) (events.map call) (fun c hc => small _ (e' ▸ List.mem_map_of_mem hc))
    _ _ _ _ _ _ _ fixed
  obtain ⟨r₀, e₀, -⟩ := spec_imp_exists (new_spec fixed)
  simp only [e₀, bind_tc_ok, e'] at run
  obtain ⟨⟨r, acts⟩, e₁, rep, out, -⟩ := spec_imp_exists run
  exact ⟨_, HI, _, _, w, e', small, _, _, _, _, _, _, _, r₀, r, acts, fixed, e₀, e₁, rep, out.symm⟩

theorem toy_length (x : Bytes) : (toy x).length = 32 := by simp [toy]

theorem pulls : Pulls := fun hw => ⟨_, _, played hw toy toy_length 2 (by omega) _ (by decide +kernel) (by decide +kernel),
  played hw toy toy_length 0 (by omega) _ (by decide +kernel) (by decide +kernel), ⟨rfl, rfl, rfl, rfl⟩,
  by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem collides : Collides := fun hw =>
  ⟨_, played hw _ (by simp) 2 (by omega) _ (by decide +kernel) (by decide +kernel), by decide +kernel⟩
theorem replays : Replays := fun hw =>
  ⟨_, played hw toy toy_length 2 (by omega) _ (by decide +kernel) (by decide +kernel), by decide +kernel⟩
theorem floors : Floors := fun hw =>
  ⟨_, played hw toy toy_length 0 (by omega) _ (by decide +kernel) (by decide +kernel), by decide +kernel,
    by decide +kernel, by decide +kernel⟩
theorem takes : Takes := fun hw =>
  ⟨_, played hw toy toy_length 0 (by omega) _ (by decide +kernel) (by decide +kernel), by decide +kernel⟩

deriving instance DecidableEq for Waiting
def nth (i : ℕ) : Turn := (turns (conf toy 0 true) line).getD i ⟨0, 0, start (conf toy 0 true), 0⟩
theorem five {α : Type} (d : α) : ∀ l : List α, l.length = 5 →
    l = l.take 1 ++ l.getD 1 d :: [l.getD 2 d] ++ l.getD 3 d :: l.drop 4
  | [_, _, _, _, _], _ => rfl
theorem later {C x} {L : List Event} {k j : ℕ} (e : k = j) (h : ∀ e ∈ L.drop (j + 1), e.time.all (Waiting.ready x < ·)) :
    ∀ l, k < l → ∀ e ∈ L[l]?, e.after C x := fun l a v hv now ht => by
  have := h v (List.mem_of_getElem? (i := l - (j + 1)) (by
    rw [List.getElem?_drop, show j + 1 + (l - (j + 1)) = l by omega]; exact hv))
  rw [show v.time = some now from ht, Option.all_some, decide_eq_true_eq] at this
  exact ⟨this.le, fun _ _ _ => this⟩
theorem line_turns : (turns (conf toy 0 true) line).map (fun t => (t.event, t.ask.peer, spans (conf toy 0 true) 1000 [t])) =
    [(8, 2), (10, 1), (11, 1), (12, 2), (13, 2)].map (fun x => (x.1, x.2, 58 * 10 ^ 6)) := by decide +kernel
theorem line_waits : (nth 1).event + 2 = (nth 3).event ∧ (nth 1).state.ask 2 ∈ (nth 1).state.waiting ∧
    ((nth 1).state.ask 2).ready ≤ (nth 1).now ∧ (nth 1).state.ask 2 ∈ (nth 3).state.waiting := by decide +kernel
theorem line_later : (nth 1).event = 10 ∧ ∀ e ∈ line.drop (10 + 1), e.time.all (((nth 1).state.ask 2).ready < ·) := by
  decide +kernel
theorem line_ahead : ((nth 1).state.ask 2).peer = 2 ∧ cycleOf (conf toy 0 true) (nth 3).state 2 + 1 < top ∧
    fills (conf toy 0 true) [nth 1, nth 2] 1 = fills (conf toy 0 true) [nth 1, nth 2] 2 + 2 := by decide +kernel
theorem spaced : Spaced := fun hw =>
  ⟨_, played hw toy toy_length 0 (by omega) _ (by decide +kernel) (by decide +kernel) true, by decide +kernel,
    line_turns, _, nth 1, [nth 2], nth 3, _, five _ _ (by simpa using congrArg List.length line_turns), line_waits.1,
    (nth 1).state.ask 2, line_waits.2.1, line_waits.2.2.1, line_waits.2.2.2, later line_later.1 line_later.2, line_ahead⟩
theorem back_turns : (turns (conf toy 0 true) (back (10 * 10 ^ 8) (11 * 10 ^ 8))).map (·.ask.peer) = [1, 2, 1, 1] := by
  decide +kernel
theorem stepsBack : Back := fun hw =>
  ⟨_, played hw toy toy_length 0 (by omega) _ (by decide +kernel) (by decide +kernel) true, by decide +kernel,
    back_turns⟩
theorem drops : Drops := fun hw =>
  ⟨_, played hw toy toy_length 0 (by omega) _ (by decide +kernel) (by decide +kernel) true, by decide +kernel⟩
theorem stands : Stands := fun hw =>
  ⟨_, played hw toy toy_length 0 (by omega) _ (by decide +kernel) (by decide +kernel), by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem turnsAndShows : Turns := fun hw =>
  ⟨_, _, played hw toy toy_length 2 (by omega) _ (by decide +kernel) (by decide +kernel), by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel,
    played hw toy toy_length 0 (by omega) _ (by decide +kernel) (by decide +kernel), by decide +kernel⟩
theorem careless : Careless := fun hw sh => by
  have big := @Rust.usize_big
  let LI : layout.Layout Unit := ⟨⟨fun x => ok x, fun _ y => ok y⟩, fun _ _ _ => ok none, fun _ _ _ => ok none, fun _ _ _ => ok none,
    fun _ _ _ => ok (some sh), fun _ _ => ok none⟩
  let HI : ext.Hash Unit := ⟨ok 32#usize, fun parts => ok (.from (toy (parts.val.map (·.val)).flatten) (by rw [toy_length]; omega))⟩
  let ly : Layout := ⟨fun _ => none, fun _ => none, fun _ => none, fun _ => some (toShape sh), fun _ => none⟩
  refine ⟨LI, HI, { conf toy 0 with layout := ly.tested 4 },
    ⟨capped (25 * 10 ^ 6), capped (10 ^ 8), capped (2 * 10 ^ 8), capped (2 * 10 ^ 9), 16#usize, 64#usize,
      some (⟨2#u32, by decide⟩ : core.num.niche_types.NonZeroU32Inner), none, 32#usize, 16#usize, 4#usize, true⟩,
    1#u64, 4#usize, some (word 0), 2#usize, Array.repeat 32#usize (byte 0),
    ⟨hw, ⟨by simp [conf], by simp [conf], toy_length, ⟨nofun, nofun, nofun, fun f s e => (ly.tested_fits 4 f s (by omega) e).1, nofun⟩, by simp [conf]⟩,
      ⟨ly, ⟨fun _ _ => (spec_ok _).2 rfl, fun _ _ => (spec_ok _).2 rfl, fun _ _ => (spec_ok _).2 rfl, fun _ _ => (spec_ok _).2 rfl,
        fun _ _ => (spec_ok _).2 rfl⟩, rfl⟩,
      ⟨(spec_ok _).2 rfl, fun _ => (spec_ok _).2 (by simp [conf])⟩, ?_, rfl, rfl, rfl, rfl, by simp [conf]⟩, fun _ => rfl⟩
  simp [conf, toSettings, most]
  exact ⟨_, rfl, rfl⟩

end Refine.ChainRelay.Witness
