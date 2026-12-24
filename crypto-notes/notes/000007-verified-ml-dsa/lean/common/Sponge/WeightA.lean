import Sponge.Path
import Sponge.Count
/-! One call of the simulator that stops, under an oracle function. -/
namespace MlDsa.Sponge
open Skel Skel.Dist Skel.Prog Classical
open Problems (Y bytesOf unifT)
open Orc (under under_bind under_ret under_fail under_coin under_ask under_map gives_under)

theorem over_nil (u : St) : over [] u = u := funext fun i => Fin.ext (Nat.mod_eq_of_lt (u i).isLt)
theorem pow_pos' (n : Nat) : (0 : Rat) ≤ 256 ^ n := Rat.pow_nonneg (by decide)
theorem new_le {b : Bytes} (hb : b.length ≤ 200) (a : St) {G : St → Rat} {c : Rat} (hc : 0 ≤ c)
    (h : ∀ u, G u ≤ if over b u = a then c else 0) : (unifT St).E G * 256 ^ 200 ≤ 256 ^ b.length * c := by
  have e : (unifT St).E G ≤ c * (unifT St).Pr fun u => decide (over b u = a) := by
    rw [Dist.Pr, ← E_mul_left]
    refine E_mono _ fun u => Rat.le_trans (h u) (le_of_eq' ?_)
    by_cases k : over b u = a
    · rw [if_pos k, decide_eq_true k]; exact (Rat.mul_one _).symm
    · rw [if_neg k, decide_eq_false k]; exact (Rat.mul_zero _).symm
  have k := Rat.mul_le_mul_of_nonneg_left (over_hit hb a) hc
  have e' := Rat.mul_le_mul_of_nonneg_right e (pow_pos' 200)
  rw [Rat.mul_assoc] at e'
  rw [Rat.mul_comm _ c]
  exact Rat.le_trans e' k

variable (next : Rule)
theorem add_length (s : Sim) (p : PQ) (a : St) : s.pairs.length ≤ (s.add next p a).pairs.length := by
  unfold Sim.add
  repeat' split
  all_goals first | exact Nat.le_refl _ | exact Nat.le_succ _

/-- What the simulator reads for the path p. -/
def reads (O : XQ → Y) (p : List Bytes) : Bytes := match parse p with
  | some (d, M, i) => (List.range (rate d)).map fun k => (byteAt O (d, M, rate d * i + k)).val
  | none => []
theorem reads_gives (O : XQ → Y) (p : List Bytes) : Gives O ((parse p).elim (.ret []) block) (reads O p) := by
  unfold reads
  rcases parse p with _ | ⟨d, M, i⟩
  · exact rfl
  · exact block_gives O d M i
theorem reads_length (O : XQ → Y) (a : St) (p : List Bytes) : (reads O p).length = (shows (a, p)).length ∧ (reads O p).length ≤ 200 := by
  unfold reads shows
  rcases parse p with _ | ⟨d, M, i⟩
  · exact ⟨rfl, Nat.zero_le _⟩
  · have := rate_le d
    simp only [List.length_map, List.length_range, true_and]; omega
theorem reads_shows {O : XQ → Y} {u : St} {p : List Bytes} : ∀ c ∈ shows (over (reads O p) u, p), byteAt O c.1 = c.2 := by
  unfold reads shows
  rcases parse p with _ | ⟨d, M, i⟩
  · exact nofun
  · intro c hc
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hc
    have hk := List.mem_range.1 hk
    have r := rate_le d
    have e : ((Fin.ofNat 200 k : Fin 200) : Nat) = k := Nat.mod_eq_of_lt (by omega)
    refine Fin.ext ?_
    simp only [over, e, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk, Option.map_some, Option.getD_some]
    exact (Nat.mod_eq_of_lt (Fin.isLt _)).symm

variable (New : Test)
/-- The answer a can come from the simulator that stops. -/
def Sim.Ok (O : XQ → Y) (s : Sim) (p : PQ) (a : St) : Prop :=
  (∀ b, s.known p = some b → a = b) ∧ s.Fresh New p a ∧ ∀ c ∈ (s.add next p a).asked, byteAt O c.1 = c.2

variable {next New} {O : XQ → Y} {s : Sim} {p : PQ} {a : St} {g : Sim → Rat}
theorem step_old {b : St} (hk : s.known p = some b) (e : s.step next p = .ret (b, s)) (hA : ∀ c ∈ s.asked, byteAt O c.1 = c.2) :
    (under O (both' next New s (.inr p))).E (fun r => if r.1 = .inr a then g r.2 else 0) * 256 ^ s.asked.length *
        256 ^ (200 * ((s.add next p a).pairs.length - s.pairs.length)) ≤
      if s.Ok next New O p a then 256 ^ (s.add next p a).asked.length * g (s.add next p a) else 0 := by
  have f : ∀ x, s.Fresh New p x := fun _ => .inl (by rw [hk]; rfl)
  have ad : s.add next p a = s := by unfold Sim.add; rw [hk]; rfl
  rw [both', e, Orc.ret_bind, if_pos (f _), under_ret, ad, Nat.sub_self, Nat.mul_zero, Rat.pow_zero, Rat.mul_one]
  by_cases k : b = a
  · subst k
    rw [if_pos rfl, if_pos ⟨fun x hx => Option.some.inj (hk.symm.trans hx), f _, by rw [ad]; exact hA⟩, Rat.mul_comm]
  · rw [if_neg fun z => k (Sum.inr.inj z), if_neg fun z => k (z.1 b hk).symm, Rat.zero_mul]
theorem step_new {b : Bytes} (hb : b.length ≤ 200) (hg : ∀ s, 0 ≤ g s) (hk : s.known p = none)
    (e : ∀ G, (under O (s.step next p)).E G = (unifT St).E fun u => G (over b u, s.add next p (over b u)))
    (hl : (s.add next p a).pairs.length = s.pairs.length + 1) (hm : (s.add next p a).asked.length = b.length + s.asked.length)
    (hA : ∀ u, over b u = a → ∀ c ∈ (s.add next p a).asked, byteAt O c.1 = c.2) :
    (under O (both' next New s (.inr p))).E (fun r => if r.1 = .inr a then g r.2 else 0) * 256 ^ s.asked.length *
        256 ^ (200 * ((s.add next p a).pairs.length - s.pairs.length)) ≤
      if s.Ok next New O p a then 256 ^ (s.add next p a).asked.length * g (s.add next p a) else 0 := by
  have c0 : (0 : Rat) ≤ if s.Ok next New O p a then g (s.add next p a) else 0 := by
    split
    · exact hg _
    · exact Rat.le_refl
  have k := new_le hb a c0 (G := fun u => (under O (if s.Fresh New p (over b u) then (Prog.ret (.inr (over b u), s.add next p (over b u)) :
      Orc ((Y ⊕ St) × Sim)) else Prog.fail)).E fun r => if r.1 = .inr a then g r.2 else 0) fun u => by
    by_cases f : s.Fresh New p (over b u)
    · rw [if_pos f, under_ret]
      by_cases z : over b u = a
      · rw [if_pos z, if_pos (congrArg _ z), if_pos ⟨fun x hx => (nomatch hk.symm.trans hx), z ▸ f, hA u z⟩, z]
      · rw [if_neg z, if_neg fun w => z (Sum.inr.inj w)]
    · rw [if_neg f, under_fail]
      split
      · exact c0
      · exact Rat.le_refl
  rw [both', under_bind, e, hl, hm, Nat.add_sub_cancel_left, Nat.mul_one, Rat.mul_assoc, Rat.mul_comm (256 ^ s.asked.length),
    ← Rat.mul_assoc]
  refine Rat.le_trans (Rat.mul_le_mul_of_nonneg_right k (pow_pos' _)) (le_of_eq' ?_)
  rw [pow_add']
  split
  · rw [Rat.mul_assoc, Rat.mul_assoc, Rat.mul_comm (g _)]
  · rw [Rat.mul_zero, Rat.zero_mul]

theorem step_le (hg : ∀ s, 0 ≤ g s) (hA : ∀ c ∈ s.asked, byteAt O c.1 = c.2) (p : PQ) (a : St) :
    (under O (both' next New s (.inr p))).E (fun r => if r.1 = .inr a then g r.2 else 0) * 256 ^ s.asked.length *
        256 ^ (200 * ((s.add next p a).pairs.length - s.pairs.length)) ≤
      if s.Ok next New O p a then 256 ^ (s.add next p a).asked.length * g (s.add next p a) else 0 := by
  obtain ⟨_ | _, x⟩ := p
  · rcases e : s.pairs.find? (·.2 = x) with _ | y
    · have hk : s.known (false, x) = none := by simp only [Sim.known, e, Option.map_none]
      have ad : ∀ a, s.add next (false, x) a = { s with pairs := (a, x) :: s.pairs } := fun a => by unfold Sim.add; rw [hk]; rfl
      refine step_new (b := []) (Nat.zero_le _) hg hk (fun G => ?_) (by rw [ad]; rfl) (by rw [ad]; exact (Nat.zero_add _).symm)
        fun _ _ => by rw [ad]; exact hA
      simp only [Sim.step, e, under_coin, under_ret, over_nil, ad]
    · exact step_old (b := y.1) (by simp only [Sim.known, e, Option.map_some]) (by simp only [Sim.step, e]) hA
  · rcases e : s.pairs.find? (·.1 = x) with _ | y
    · have hk : s.known (true, x) = none := by simp only [Sim.known, e, Option.map_none]
      rcases e' : next s x with _ | q
      · have ad : ∀ a, s.add next (true, x) a = { s with pairs := (x, a) :: s.pairs } := fun a => by
          unfold Sim.add; rw [hk]; simp only [e']; rfl
        refine step_new (b := []) (Nat.zero_le _) hg hk (fun G => ?_) (by rw [ad]; rfl) (by rw [ad]; exact (Nat.zero_add _).symm)
          fun _ _ => by rw [ad]; exact hA
        simp only [Sim.step, e, e', under_coin, under_ret, over_nil, ad]
      · have ad : ∀ a, s.add next (true, x) a = ⟨(x, a) :: s.pairs, (a, q) :: s.nodes⟩ := fun a => by
          unfold Sim.add; rw [hk]; simp only [e']; rfl
        have as : ∀ a, (s.add next (true, x) a).asked = shows (a, q) ++ s.asked := fun a => by rw [ad]; rfl
        have rl := reads_length O a q
        refine step_new rl.2 hg hk (fun G => ?_) (by rw [ad]; rfl) (by rw [as, List.length_append, rl.1]) fun u hu c hc => ?_
        · simp only [Sim.step, e, e', under_coin, under_map, gives_under (reads_gives O _), ad]
        · rw [as] at hc
          exact (List.mem_append.1 hc).elim (fun hc => reads_shows c (hu ▸ hc)) (hA c)
    · exact step_old (b := y.2) (by simp only [Sim.known, e, Option.map_some]) (by simp only [Sim.step, e]) hA
end MlDsa.Sponge
