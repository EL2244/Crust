import Moulin.Proof.Engine.TossGain
import Moulin.Proof.Engine.TossTidyBase
import Moulin.Proof.Engine.TossUnder
open Common Common.Coin Shared.Circuit Moulin.Base
noncomputable section
namespace Moulin.Engine
open Classical Finset Function
open scoped ENNReal
variable {G : Setup} {F : Face G} {β γ : Type}
abbrev Lower (F : Face G) := Coin.Prog (Down F) Down.Reply

section
variable (H : Bytes → Out) (U : Upper F) (h : Server F) (w : Book G × World G) (t : U.σ)
  (g : β → Book G × World G → U.σ → ℝ≥0∞)
def val (q : Lower F β) (w : Book G × World G) (t : U.σ) (g : β → Book G × World G → U.σ → ℝ≥0∞) : ℝ≥0∞ :=
  mean (lawU H U (q.serve h w) t) fun r => g r.1.1 r.1.2 r.2
theorem val_pure (b : β) : val H U h (pure b) w t g = g b w t := mean_pure _ _
theorem val_bind (q : Lower F γ) (k : γ → Lower F β) :
    val H U h (q >>= k) w t g = val H U h q w t fun b w t => val H U h (k b) w t g := by
  simp only [val, serve_bind, lawU_bind, mean_bind]
theorem val_map (f : γ → β) (q : Lower F γ) : val H U h (f <$> q) w t g = val H U h q w t fun b => g (f b) := by
  simp only [val, serve_map, lawU_map, mean_map]
theorem val_unif [Fintype β] [Nonempty β] : val H U h (Coin.unif β) w t g = mean (Common.unif β) fun b => g b w t := by
  simp only [val, serve_unif, lawU_map, lawU_unif, mean_map]
theorem val_call (x : Down F) (g : x.Reply → Book G × World G → U.σ → ℝ≥0∞) :
    val H U h (Coin.call x) w t g = mean (lawU H U (h x w) t) fun r => g r.1.1 r.1.2 r.2 := by
  rw [val, Coin.call, serve_ask]
  exact congrArg (fun q => mean (lawU H U q t) _) (bind_pure _)
theorem mean_stacked (κ : Reader G) (x : Act F) (u : Opened G) (g : x.Reply → Opened G × Book G × World G → U.σ → ℝ≥0∞) :
    mean (lawU H U (stacked κ h x (u, w)) t) (fun r => g r.1.1 r.1.2 r.2) =
      val H U h (layer κ x u) w t fun y w t => g y.1 (y.2, w) t := by
  simp only [stacked, lawU_map, mean_map, val]
end

def World.seen (w : World G) : List (Party G × Digest G × Option Echo) :=
  w.runs.map fun a => (a.party, a.dg, a.wait.bind (·.1))
variable (κ : Reader G) (c : ℕ) (r : Common G) (held : Fin 192 → Cell → Fq) (off : Dealt) (u : Opened G) (j : Party G) (d : Digest G) (e : Echo)
def opensAt : Lower F (Option Piece × Opened G) :=
  if j ∉ e.pieces d.1 ∨ (u.lookup (j, e, d)).isSome then pure (none, u) else
    (fun x : Piece => (some x, ((j, e, d), x) :: u)) <$>
      if ∃ i ∈ e.pieces d.1 \ G.C, List.lookup (i, e, d) (((j, e, d), 0) :: u) = none then Coin.unif Piece
      else Coin.call (Down.pick e d fun x => spot κ (((j, e, d), x) :: u) e d)
def passOn : Lower F ((Seen G × Option Piece) × Opened G) :=
  Coin.call (Down.move (.reply c r held off)) >>= fun y : Seen G => (fun z => ((y, z.1), z.2)) <$> opens κ c u
noncomputable def Common.listed (r : Common G) (κ : Reader G) (i : Party G) : Piece := κ.piece (r.aux i)
def replyAt : Lower F ((Seen G × Option Piece) × Opened G) :=
  if (∀ i ∈ e.pieces d.1 \ G.C, ∃ d' : Digest G, d'.held j = d.held j ∧ u.lookup (i, e, d'.under e) = some (r.listed κ i)) ∧
      ((e = .four ∨ j ∈ d.1.old) → ∀ i ∈ e.pieces d.1 ∩ G.C, r.listed κ i = pledged κ e d i) then
    if e = .four ∨ j ∈ d.1.old then Coin.call (Down.ask (point κ e d (r.listed κ))) >>= fun y : Val G =>
      Coin.call (Down.fix e d y) >>= fun _ => passOn κ c r held off u
    else passOn κ c r held off u
  else (fun _ => ((none, none), u)) <$> Coin.call (Down.move (.audit c))
variable {κ c j d e} {h : Server F} {w : Book G × World G} (hl : h (.move .look) w = pure (w.2.seen, w))
include hl
theorem serve_look (k : List (Party G × Digest G × Option Echo) → Lower F β) :
    (Coin.call (Down.move .look) >>= k).serve h w = (k w.2.seen).serve h w := by
  rw [call_bind, serve_ask, hl]; rfl
variable (H : Bytes → Out) (U : Upper F) (t : U.σ)
theorem opens_some (hs : w.2.seen[c]? = some (j, d, some e)) (g) :
    val H U h (opens κ c u) w t g = val H U h (opensAt κ u j (d.under e) e) w t g := by
  rw [val, opens, serve_look hl]; simp only [hs]; rfl
theorem opens_none (hs : ∀ j d e, w.2.seen[c]? ≠ some (j, d, some e)) (g) :
    val H U h (opens κ c u) w t g = g (none, u) w t := by
  rw [val, opens, serve_look hl]
  split
  · next hs' => exact absurd hs' (hs _ _ _)
  · exact mean_pure _ _
theorem reply_some (hs : w.2.seen[c]? = some (j, d, some e)) (g) :
    val H U h (layer κ (.move (.reply c r held off)) u) w t g = val H U h (replyAt κ c r held off u j d e) w t g := by
  rw [val, layer, serve_look hl]; simp only [hs]; rfl
theorem reply_none (hs : ∀ j d e, w.2.seen[c]? ≠ some (j, d, some e)) (g) :
    val H U h (layer κ (.move (.reply c r held off)) u) w t g = val H U h (passOn κ c r held off u) w t g := by
  rw [val, layer, serve_look hl]
  split
  · next hs' => exact absurd hs' (hs _ _ _)
  · rfl
omit hl
theorem seen_cases (w : World G) (c : ℕ) :
    (∃ a e k, w.runs[c]? = some a ∧ a.wait = some (some e, k) ∧ w.seen[c]? = some (a.party, a.dg, some e)) ∨
    (∀ j d e, w.seen[c]? ≠ some (j, d, some e)) ∧ ∀ r held off, w.aim (F := F) (.reply c r held off) = none := by
  rcases ha : w.runs[c]? with _ | a
  · exact .inr ⟨by simp [World.seen, ha], by simp [World.aim, ha]⟩
  · rcases hw : a.wait with _ | ⟨_ | e, k⟩
    · exact .inr ⟨by simp [World.seen, ha, hw], by simp [World.aim, ha, hw]⟩
    · exact .inr ⟨by simp [World.seen, ha, hw], by simp [World.aim, ha, hw]⟩
    · exact .inl ⟨a, e, k, rfl, hw, by simp [World.seen, ha, hw]⟩
theorem aim_reply {w : World G} {a : Run G} {k} (ha : w.runs[c]? = some a) (hw : a.wait = some (some e, k)) :
    w.aim (F := F) (.reply c r held off) = if e = .four ∨ a.party ∈ a.dg.1.old then some (e, a.dg) else none := by
  simp [World.aim, ha, hw]
theorem point_listed {l : Opened G} (h1 : ∀ i ∈ e.pieces d.1 \ G.C, l.lookup (i, e, d.under e) = some (r.listed κ i))
    (h2 : ∀ i ∈ e.pieces d.1 ∩ G.C, r.listed κ i = pledged κ e d i) : point κ e d (r.listed κ) = spot κ l e (d.under e) := by
  unfold spot
  rw [point_under]
  unfold point
  congr 2
  refine sum_congr rfl fun i hi => ?_
  beta_reduce
  split
  · next hc => rw [pledged_under hi]; exact h2 i (mem_inter.2 ⟨hi, hc⟩)
  · next hc => rw [h1 i (mem_sdiff.2 ⟨hi, hc⟩)]; rfl
end Moulin.Engine
