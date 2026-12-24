import MoulinMajority.Adaptive.OnBytes.Counted.Witness.WholeSteps
/-! # The reply to a fall gives all that the fall shows -/
noncomputable section
namespace MoulinMajority.Adaptive.OnBytes.Counted.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinMajority.Adaptive.Counted.Front (Short)
open MoulinMajority.Adaptive.Counted.Witness (past_zero)
open MoulinMajority.Adaptive.OnBytes.Witness
variable {G : Setup} {α β : Type} {k : Kit G}

/-- The code of the vault leaves the steps slim. -/
def Keeps (k : Kit G) (p : Low G β) : Prop := ∀ m : Stand G × (Lows k).σ, Slim m.1 → Leaves (fun r => Slim r.2.1) (p.serve (lowH k) m)
theorem Keeps.bind {p : Low G α} {f : α → Low G β} (h : Keeps k p) (hf : ∀ a, Keeps k (f a)) : Keeps k (p >>= f) := fun m u =>
  serve_bind_ (lowH k) p f m ▸ (h m u).bind fun r => hf r.1 r.2
variable (hG : G.Fit)
include hG
theorem keeps_plain {p : Low G β} (h : Only Plain p) : Keeps k p := fun m u => by
  refine Only.leaves (B := fun m : Stand G × (Lows k).σ => Slim m.1) ?_ m h u
  rintro (y | y) ⟨z, lo⟩ v b
  · exact Leaves.map _ (lv_via _ (slim_answer hG y v b))
  · exact Leaves.map _ (Leaves.bind (lv_any _) fun _ _ => b)
theorem keeps_wide (x e r p d) : Keeps k (wideStep false x e r p d) := fun ⟨z, lo⟩ u => by
  refine Leaves.bind (P := fun y : Vals × Stand G × (Lows k).σ => Short y.1 ∧ Slim y.2.1) ?_ fun y h =>
    keeps_plain hG (p := bare (.reply e r p d y.1)) ⟨h.1, fun _ => trivial⟩ y.2 h.2
  refine Leaves.map _ (Leaves.bind (P := fun y : Vals × (Lows k).σ => Short y.1) (lv_right (Leaves.map _ (lv_fst (P := fun y : Vals × Safe G => Short y.1) _ ?_ _))) fun _ h => ⟨h, u⟩)
  exact Leaves.map _ (.of_forall (fun _ n hn => if_neg (by omega)) _)
theorem keeps_vault (x : Vault G) : Keeps k (x.answer false) := by
  have sf (y : SecretCall G) : Only Plain (safely y) := only_one trivial
  have two {α β γ : Type} {p : Low G α} {q : Low G β} (f : α → β → γ) (a : Only Plain p) (b : Only Plain q) : Only Plain (f <$> p <*> q) :=
    Only.bind (f := fun g : β → γ => g <$> q) (fun _ => b.map _) (a.map _)
  have arc (l : Link G) (o i j) : Only Plain (l.streamsFor o i j) := by
    refine Only.bind (fun _ => by exact trivial) (only_mapM (fun u => two _ ?_ ?_) _)
    all_goals dsimp only; split_ifs; exacts [sf _, sf _, trivial]
  have seeds (l : Link G) (L d) : Only Plain (l.discloseSeeds false L d) := .map _ (only_mapM (fun _ => by exact sf _) _)
  cases x with
  | fall => exact keeps_plain hG (.bind (fun _ => .map _ (sf _)) (only_mapM (fun _ => .map _ (only_one (by exact trivial))) _))
  | count | look => exact keeps_plain hG (.map _ (only_one (by exact trivial)))
  | ora | start | sign => exact keeps_plain hG (only_one (by exact trivial))
  | sec y => exact keeps_plain hG (sf y)
  | audit l b => exact keeps_plain hG (seeds ..)
  | abort l =>
    refine keeps_plain hG (?_ : Only _ (match l.runBelow with | .inl e => _ | _ => _))
    rcases l.runBelow with e | e
    · refine ⟨trivial, fun y => ?_⟩
      rcases y with _ | _ | _ | ⟨keys, d⟩ <;> try trivial
      exact two _ (seeds ..) (.map _ (only_mapM (fun _ => by exact sf _) _))
    · trivial
  | step l r p =>
    show Keeps k (l.runBelow.elim _ _)
    rcases l.runBelow with e | e
    swap; · exact keeps_plain hG (only_one (by exact trivial))
    refine .bind (keeps_plain hG (only_mapM (fun j => two _ (arc ..) (arc ..)) _)) fun _ => ?_
    dsimp only
    split
    all_goals
      refine .bind (keeps_plain hG ?_) fun _ => ?_
      · first | exact only_mapM (fun _ => by exact sf _) _ | exact trivial
      · cases l.wide
        exacts [keeps_plain hG (only_one (by exact past_zero)), keeps_wide hG _ _ _ _ _]
theorem slim_host (x : ByteMove G) (s : OnBytes.Witness.St k) (u : Slim s.steps) : Leaves (fun r => Slim r.2.1.2.2) ((Γ k).host x s) := by
  rw [host_serve]
  exact Leaves.map _ (lv_snd (B := fun m : (Mid G).σ × (Lows k).σ => Slim m.1.2) _
    (fun q m h => (hand_vault k q m.1.2 m.2).symm ▸ Leaves.map _ (keeps_vault hG q _ h)) _ _ u)
omit hG
theorem head_short {x : Vals} (h : Short x) : head x = x := funext fun n => by
  unfold head; split_ifs with c
  exacts [rfl, (h n (not_lt.1 c)).symm]
theorem whole (shows : Shows) : Whole := fun G k g pk s h y s' hG got a => by
  obtain ⟨ag, dr, -⟩ := (onEachPath G k g).1 pk s got
  obtain ⟨s₀, l, f, p⟩ := got
  have u := (Always.along (B := fun s => Slim s.steps) (slim_host hG) p (by rw [(first_state f).2.1]; exact ⟨⟨nofun, nofun⟩, nofun, nofun⟩)).2
  have one {r s''} (e : fixed g (Hop.raise ((Γ k).host (.fall h) s)) = .pure (r, s'')) : some y = r := by
    rw [OnBytes.Witness.Answers, e] at a; exact (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).1 a)).1
  by_cases c : k.host h = h ∧ h ∉ s.wire.fallen ∧ G.Bears (s.wire.fallen ∪ k.places h)
  swap; · cases one (refused G k g s h ((not_and_or.1 c).imp_right fun c => (not_and_or.1 c).imp_left not_not.1))
  obtain ⟨y', _, e, -, -, what, -⟩ := served G k g s h ag dr c.1 c.2.1 c.2.2
  cases one e
  have same {α : Type} {f : α → α} {l : List α} (e : ∀ a ∈ l, f a = a) : l.map f = l := (List.map_congr_left e).trans (List.map_id' l)
  refine (shows.1 G y).trans (Prod.ext rfl (same fun x m => Prod.ext rfl (Prod.ext (same fun v n => Prod.ext rfl ?_) (same fun v n => Prod.ext rfl ?_))))
  · obtain ⟨b, q, rfl⟩ := List.mem_map.1 ((what x m).2 ▸ n)
    have o := (u.1 b (List.mem_of_mem_filter q)).1
    funext i
    dsimp only; split_ifs with c
    exacts [head_short (o i).1, ((o i).2 c).symm]
  · exact head_short (u.2 _ (((what x m).1 _ _).1 n))
end MoulinMajority.Adaptive.OnBytes.Counted.Witness
