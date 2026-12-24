import NistP.Edge.Spec.Shake
import NistP.Edge.Sponge.Hashes
import NistP.Edge.Sponge.Permute4
import NistP.Edge.Sponge.Permute8
/-! # The functions of shake256.h compute SHAKE256 -/
namespace NistP.Edge.Shake
variable {P : Program} {X : Outside} {ρ : String → String} {γ : Nat → Nat}

theorem shrink_writes : ∀ (l : List (Ptr × Bytes)) (m : Mem), (m.writes l).shrink m.size = m.writes l
  | [], m => m.shrink_size
  | x :: l, m => by rw [← Mem.size_write m x.1 (x.2.map .byte)]; exact shrink_writes l _

theorem shakes {T G} (h : Hashing P X ρ 384 T G) :
    Shakes P X (ρ "shake256_init") (ρ "shake256_absorb") (ρ "shake256_finish") (ρ "shake256_squeeze") := by
  refine ⟨T, G, fun m s hl hs => ⟨?_, fun msg k => ⟨fun v l a b c => ?_, ?_⟩, fun msg k p n a b c d => ?_⟩⟩
  · obtain ⟨_, _, r, c, t, rfl, rfl⟩ := h.init hl hs
    exact r.runs.elim fun seen e => ⟨c, seen, h.takes_len t, t, e⟩
  · obtain ⟨_, _, r, c, t, rfl, rfl⟩ := h.absorb hl hs rfl k a b c
    exact r.runs.elim fun seen e => ⟨c, seen, h.takes_len t, t, e⟩
  · obtain ⟨_, _, r, c, t, rfl, rfl⟩ := h.finish hl hs rfl k
    exact r.runs.elim fun seen e => ⟨c, seen, h.gives_len t, t, e⟩
  · obtain ⟨_, _, r, c, t, rfl, rfl⟩ := h.squeeze hl hs rfl a b c d
    exact r.runs.elim fun seen e => ⟨c, seen, h.gives_len t, t, e⟩

def lanesOf4 : Program := ⟨[("shake256_lanes", Text.shake4.shake256_lanes)], Text.shake4.data⟩
def readings4 : List Program := [Text.shake4, Text.shake4Slow]

theorem lanes4 (hP : P.Has lanesOf4 ρ γ) : ShakesMany P X (ρ "shake256_lanes") 4 := by
  intro m pin pout ins outs msg len n hl hn hlen hi ho E hm ha
  have hf := hP.funcs "shake256_lanes" Text.shake4.shake256_lanes rfl
  rw [shape4] at hf
  have := many_ok (X := X) (.inl ⟨rfl, rfl, rfl, rfl, rfl⟩) rfl rfl turns4 (rename_many ▸ hf :) (hP.block hl 0 (by decide +kernel))
    hn hlen rfl hi.1 hi.2 ho.1 ho.2 hm ha
  rw [WritesAll, writes_append]
  exact this.runs

theorem many4 {S : Program} (hS : S ∈ readings4) (hP : P.Has S ρ γ) : ShakesMany P X (ρ "shake256_many") 4 := by
  intro m pin pout ins outs msg len n hl hn hlen hi ho E hm ha
  simp only [readings4, List.mem_cons, List.not_mem_nil, or_false] at hS
  rcases hS with rfl | rfl
  all_goals
    obtain ⟨seen, hr⟩ := lanes4 (X := X) (hP.part (.of_check (by decide +kernel))) m pin pout ins outs msg len n hl hn hlen hi ho hm ha
    have hr := hr.ran
    have hp := probe (X := X) (m := m) (hP.part (R := prober) (.of_check (by decide +kernel))) 64 (by decide)
    refine Ran.runs ?_
    edge_enter hP
    edge calls [hp, hr]
    exact ⟨rfl, shrink_writes ..⟩

def lanesOf8 : Program := ⟨[("shake256_lanes", Text.shake8.shake256_lanes)], Text.shake8.data⟩
def readings8 : List Program := [Text.shake8, Text.shake8Slow]

theorem lanes8 (hP : P.Has lanesOf8 ρ γ) : ShakesMany P X (ρ "shake256_lanes") 8 := by
  intro m pin pout ins outs msg len n hl hn hlen hi ho E hm ha
  have hf := hP.funcs "shake256_lanes" Text.shake8.shake256_lanes rfl
  rw [shape8] at hf
  have := many_ok (X := X) (.inr ⟨rfl, rfl, rfl, rfl, rfl⟩) rfl rfl turns8 (rename_many ▸ hf :) (hP.block hl 0 (by decide +kernel))
    hn hlen rfl hi.1 hi.2 ho.1 ho.2 hm ha
  rw [WritesAll, writes_append]
  exact this.runs

theorem many8 {S : Program} (hS : S ∈ readings8) (hP : P.Has S ρ γ) : ShakesMany P X (ρ "shake256_many") 8 := by
  intro m pin pout ins outs msg len n hl hn hlen hi ho E hm ha
  simp only [readings8, List.mem_cons, List.not_mem_nil, or_false] at hS
  rcases hS with rfl | rfl
  all_goals
    obtain ⟨seen, hr⟩ := lanes8 (X := X) (hP.part (.of_check (by decide +kernel))) m pin pout ins outs msg len n hl hn hlen hi ho hm ha
    have hr := hr.ran
    have hp := probe (X := X) (m := m) (hP.part (R := prober) (.of_check (by decide +kernel))) 64 (by decide)
    refine Ran.runs ?_
    edge_enter hP
    edge calls [hp, hr]
    exact ⟨rfl, shrink_writes ..⟩

/-- STATUS: shake256_init, _absorb, _finish and _squeeze, read from shake256.h with optimisation and without SHAKE256_WIDTH, take a message in pieces
and give SHAKE256 of it in pieces, each piece of any length below 2^62; they end, and write the state and the output only. -/
theorem shake256 (X : Outside) : Shakes Text.shake X "shake256_init" "shake256_absorb" "shake256_finish" "shake256_squeeze" :=
  shakes (ρ := id) (hashing (S := Text.shake) (by simp [readings]) (.of_check (γ := id) (by decide +kernel)))

/-- STATUS: shake256_init, _absorb, _finish and _squeeze, read from shake256.h without optimisation and without SHAKE256_WIDTH, take a message in pieces
and give SHAKE256 of it in pieces, each piece of any length below 2^62; they end, and write the state and the output only. -/
theorem shake256Slow (X : Outside) : Shakes Text.shakeSlow X "shake256_init" "shake256_absorb" "shake256_finish" "shake256_squeeze" :=
  shakes (ρ := id) (hashing (S := Text.shakeSlow) (by simp [readings]) (.of_check (γ := id) (by decide +kernel)))

/-- STATUS: With SHAKE256_LANES=4, shake256_many, read with optimisation and with its vectors lane by lane, gives up to 136 bytes of SHAKE256 of each of 4 strings of one length below 2^32; each has room up to the end of its last block and is padded in place. -/
theorem shake256_many4 (X : Outside) : ShakesMany Text.shake4 X "shake256_many" 4 :=
  many4 (S := Text.shake4) (ρ := id) (by simp [readings4]) (.of_check (γ := id) (by decide +kernel))

/-- STATUS: With SHAKE256_LANES=4, shake256_many, read without optimisation and with its vectors lane by lane, gives up to 136 bytes of SHAKE256 of each of 4 strings of one length below 2^32; each has room up to the end of its last block and is padded in place. -/
theorem shake256_many4Slow (X : Outside) : ShakesMany Text.shake4Slow X "shake256_many" 4 :=
  many4 (S := Text.shake4Slow) (ρ := id) (by simp [readings4]) (.of_check (γ := id) (by decide +kernel))

/-- STATUS: With SHAKE256_LANES=8, shake256_many, read with optimisation and with its vectors lane by lane, gives up to 136 bytes of SHAKE256 of each of 8 strings of one length below 2^32; each has room up to the end of its last block and is padded in place. -/
theorem shake256_many8 (X : Outside) : ShakesMany Text.shake8 X "shake256_many" 8 :=
  many8 (S := Text.shake8) (ρ := id) (by simp [readings8]) (.of_check (γ := id) (by decide +kernel))

/-- STATUS: With SHAKE256_LANES=8, shake256_many, read without optimisation and with its vectors lane by lane, gives up to 136 bytes of SHAKE256 of each of 8 strings of one length below 2^32; each has room up to the end of its last block and is padded in place. -/
theorem shake256_many8Slow (X : Outside) : ShakesMany Text.shake8Slow X "shake256_many" 8 :=
  many8 (S := Text.shake8Slow) (ρ := id) (by simp [readings8]) (.of_check (γ := id) (by decide +kernel))

end NistP.Edge.Shake
