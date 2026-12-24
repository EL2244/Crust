import MoulinCores.Proof.Close.Keeps
import MoulinCores.Proof.Close.Merge

/-! # The values of an attempt, given what has shown -/
noncomputable section
namespace MoulinCores.Close
open Common Common.KeyOnly Finset Function Classical
/-- `unif_merge` and `OneCell` under any test of equality on the names. -/
theorem unif_merged {ι β γ : Type} [Fintype ι] [DecidableEq ι] [Fintype β] [Nonempty β] (P : ι → Prop) (F : (ι → β) → PMF γ) :
    ((unif (ι → β)).bind fun w => (unif (ι → β)).bind fun w' => F (merge P w w')) = (unif (ι → β)).bind F := by
  convert unif_merge P F
theorem oneCell {Q υ σ ι β : Type} {R : Q → Type} [DecidableEq ι] {L : (x : Q) → υ → PMF (R x × υ)}
    {E : (x : Q) → σ × (ι → β) → PMF (R x × σ × (ι → β))} {pr : υ → σ} {post : υ → ι → PMF β} {x : Q} {u : υ} (a : ι)
    (f : β → PMF (R x × σ × β)) (reads : ∀ m, E x (pr u, m) = (f (m a)).map fun r => (r.1, r.2.1, update m a r.2.2))
    (agrees : (post u a).bind f = (L x u).bind fun r => (post r.2 a).map fun h => (r.1, pr r.2, h))
    (others : ∀ r ∈ (L x u).support, ∀ b, b ≠ a → post r.2 b = post u b) : ∃ a f, OneCell L E pr post x u a f :=
  ⟨a, f, fun m => by convert reads m, agrees, others⟩

variable {p : Profile} {N : Counts} (ball : Seed → Out) (k : Public) (u : Lazy p)

/-- The attempt has read this place under the challenge `c`. -/
def Lazy.Read (a : Name) (c : Chal) (i : Place) : Prop := u.seen.reader ((u.seen.plan a).born (p.slot i), p.slot i) = some (some (a, c))
def Lazy.answer (a : Name) : PMF Out := if a ∈ u.seen.settled then .pure (u.value a) else unif Out
def Lazy.response (a : Name) (w : High) (ψ : Vec 6 Fq) (c : Chal) : PMF (Vec 5 Fq) :=
  (u.z a).elim (onCoset k (u.seen.plan a) (u.seen.moves a) (target k (u.seen.error a) ((u.seen.turn a).getD 0) w ψ c)) .pure
/-- The low part and the response, given the arc and the value of the hash. -/
def Lazy.rest (a : Name) (w : High) (o : Out) : PMF Ahead := (unif (Vec 6 Fq)).bind fun ψ =>
  (u.response k a w (merge (u.Read a (chalOf ball o)) (u.seen.lows a) ψ) (chalOf ball o)).map fun z =>
    ⟨o, chalOf ball o, w, merge (u.Read a (chalOf ball o)) (u.seen.lows a) ψ, z⟩
def post (a : Name) : PMF Ahead :=
  if u.seen.turn a = none then .pure {} else (unif High).bind fun w => (u.answer a).bind fun o => u.rest ball k a (u.fill a w) o

variable {ball k u}
theorem post_congr {u' : Lazy p} {b : Name} (h1 : u'.seen.turn b = u.seen.turn b)
    (h : u.seen.turn b ≠ none → (b ∈ u'.seen.settled ↔ b ∈ u.seen.settled) ∧ u'.seen.tops b = u.seen.tops b ∧ u'.arc b = u.arc b ∧
      u'.value b = u.value b ∧ u'.z b = u.z b ∧ u'.seen.lows b = u.seen.lows b ∧ u'.seen.error b = u.seen.error b ∧
      u'.seen.moves b = u.seen.moves b ∧ u'.seen.plan b = u.seen.plan b ∧
      ∀ l c, u'.seen.reader l = some (some (b, c)) ↔ u.seen.reader l = some (some (b, c))) : post ball k u' b = post ball k u b := by
  unfold post
  rw [h1]
  split_ifs with t
  · rfl
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩ := h t
  have e11 (c) : u'.Read b c = u.Read b c := funext fun i => by simp only [Lazy.Read, e9, e10]
  have e12 : u'.fill b = u.fill b := funext fun w => funext fun i => by simp only [Lazy.fill, e1, e2, e3]
  simp only [Lazy.answer, Lazy.rest, Lazy.response, h1, e1, e4, e5, e6, e7, e8, e9, e11, e12]
theorem post_rounded {a : Name} (h : u.seen.turn a ≠ none) :
    post ball k u a = (unif High).bind fun w => (u.answer a).bind fun o => u.rest ball k a (u.fill a w) o := if_neg h
theorem post_settled (h : Sound N u) {a : Name} (ha : a ∈ u.seen.settled) : post ball k u a = u.rest ball k a (u.arc a) (u.value a) := by
  rw [post_rounded (h.counted.settled ha)]
  simp only [Lazy.fill_settled ha, Lazy.answer, ha, if_true, PMF.pure_bind, PMF.bind_const]
/-- The arc, the value and the challenge of a draw are the given ones. -/
theorem rest_bind {γ : Type} (a : Name) (w : High) (o : Out) (F : High → Out → Chal → Ahead → PMF γ) :
    ((u.rest ball k a w o).bind fun h => F h.arc h.value h.chal h) = (u.rest ball k a w o).bind (F w o (chalOf ball o)) := by
  simp only [Lazy.rest, PMF.bind_bind, PMF.bind_map, comp_def]

/-- The call leaves the values of the attempt `b` alone. -/
def Spares (b : Name) : Ask p → Prop | .round a .. | .top a _ | .settle a _ | .low a .. => b ≠ a | _ => True
/-- The calls after which each attempt keeps its distribution. -/
theorem post_plain (h : Sound N u) {x : Ask p} (hx : u.seen.Allows N x) (r : x.Reply) (b : Name) (hb : Spares b x) :
    post ball k { u with seen := u.seen.note x r } b = post ball k u b := by
  cases x with
  | key | check | nonce | kit | block | spoilDither | mask | verdict => rfl
  | truth a v => simp only [Seen.note]; split_ifs <;> rfl
  | start a π =>
    refine post_congr rfl fun t => ⟨.rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, plan_start π fun e => ?_, fun _ _ => .rfl⟩
    exact (h.counted.rounded b t).1 (e ▸ hx.1)
  | enter a j R v =>
    refine post_congr rfl fun t => ?_
    have e : b ≠ a := fun e => hx.2 (by subst e; rw [(h.counted.rounded b t).2]; exact hx.1)
    exact ⟨.rfl, rfl, rfl, rfl, rfl, rfl, update_of_ne e .., update_of_ne e .., rfl, fun _ _ => .rfl⟩
  | round a J υ v => exact post_congr (update_of_ne hb ..) fun _ => ⟨.rfl, rfl, rfl, rfl, rfl, rfl, update_of_ne hb .., rfl, rfl, fun _ _ => .rfl⟩
  | spoilBlock l =>
    refine post_congr rfl fun _ => ⟨.rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun l' c => ?_⟩
    by_cases e : l' = l
    · simp [Seen.note, e, hx.2]
    · simp [Seen.note, e]
  | top a slots => exact post_congr rfl fun _ => ⟨.rfl, update_of_ne hb .., rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => .rfl⟩
  | settle a msg => exact post_congr rfl fun _ => ⟨by simp [Seen.note, show b ≠ a from hb], rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => .rfl⟩
  | low a slots c =>
    refine post_congr rfl fun _ => ⟨.rfl, rfl, rfl, rfl, rfl, update_of_ne hb .., rfl, rfl, rfl, fun l c' => ?_⟩
    simp only [Seen.note]
    split_ifs with e
    · have := hx.2.2 l.2 e.1
      rw [← e.2] at this
      simp [this, show a ≠ b from Ne.symm hb]
    · rfl
/-- Changes of the arc, the value and the response at `a` do not reach other attempts. -/
theorem post_other {a b : Name} (hb : b ≠ a) (w : High) (o : Out) (z : Option (Vec 5 Fq)) (n : ℕ) :
    post ball k { u with arc := update u.arc a w } b = post ball k u b ∧
    post ball k { u with arc := update u.arc a w, value := update u.value a o, count := n } b = post ball k u b ∧
    post ball k { u with z := update u.z a z } b = post ball k u b :=
  ⟨post_congr rfl fun _ => ⟨.rfl, rfl, update_of_ne hb .., rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => .rfl⟩,
   post_congr rfl fun _ => ⟨.rfl, rfl, update_of_ne hb .., update_of_ne hb .., rfl, rfl, rfl, rfl, rfl, fun _ _ => .rfl⟩,
   post_congr rfl fun _ => ⟨.rfl, rfl, rfl, rfl, update_of_ne hb .., rfl, rfl, rfl, rfl, fun _ _ => .rfl⟩⟩

end MoulinCores.Close
