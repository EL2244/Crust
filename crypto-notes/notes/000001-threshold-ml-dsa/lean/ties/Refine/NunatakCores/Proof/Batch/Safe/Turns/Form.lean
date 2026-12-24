import Refine.NunatakCores.Proof.Batch.Safe.Base
/-! # Sums of bits that are formed -/
noncomputable section
namespace Refine.NunatakCores.Prep.Sound
open Aeneas Aeneas.Std Rust nunatak_cores Refine.SeedEngine Refine.SeedEngine.Batch Classical
open seed_engine (Abort keys.Keys)
open seed_engine.program (Plan Wire Public Family)
open nunatak_cores.profile (Profile Roles)
open nunatak_cores.layout (Layout Slot Fresh Piece Origin)
open Common (Bytes)
open Refine.NunatakCores.Proof Refine.SeedEngine.Batch.Proof.Safe
variable {x : Party} {P : Plan} {me : ℕ} {m m' : Mem}

/-- The pass over the sums l that wait. -/
def sweep (P : Plan) (me : ℕ) (l : List ℕ) (a : Mem × List ℕ) : Mem × List ℕ :=
  l.foldl (init := a) fun a w => if Formable P a.1 w me then (formed P a.1 w me, a.2) else (a.1, a.2 ++ [w])
theorem sweep_cons (w : ℕ) (l : List ℕ) (a : Mem × List ℕ) :
    sweep P me (w :: l) a = sweep P me l (if Formable P a.1 w me then (formed P a.1 w me, a.2) else (a.1, a.2 ++ [w])) := rfl
theorem local_bit {w : ℕ} (h : NodeOk P w) (lo : Local (node P w).op) : (node P w).ring = .Bit := by
  obtain ⟨-, -, -, -, h⟩ := h
  revert h lo
  cases (node P w).op <;> simp only [Local] <;> tauto
theorem formed_rest {w : ℕ} (b : (node P w).ring = .Bit) : (formed P m w me).publics = m.publics ∧ (formed P m w me).handed = m.handed ∧
    ∀ u, (node P u).ring = .Residue → (formed P m w me).values u = m.values u := by
  unfold formed
  dsimp only
  split
  · exact ⟨rfl, rfl, fun _ _ => rfl⟩
  · refine ⟨rfl, rfl, fun u e => ?_⟩
    dsimp only
    split
    · exact Function.update_of_ne (by rintro rfl; cases b.symm.trans e) ..
    · rfl
theorem sweep_rest (hp : Plain P) (l : List ℕ) (hl : ∀ w ∈ l, w < P.nodes.val.length ∧ Local (node P w).op) (a : Mem × List ℕ) :
    (sweep P me l a).1.publics = a.1.publics ∧ (sweep P me l a).1.handed = a.1.handed ∧
      (∀ u, (node P u).ring = .Residue → (sweep P me l a).1.values u = a.1.values u) ∧ (sweep P me l a).2.Sublist (a.2 ++ l) := by
  induction l generalizing a with
  | nil => exact ⟨rfl, rfl, fun _ _ => rfl, by simp [sweep]⟩
  | cons w l ih =>
    have hw := hl w List.mem_cons_self
    obtain ⟨h1, h2, h3, h4⟩ := ih (fun u t => hl u (List.mem_cons_of_mem _ t))
      (if Formable P a.1 w me then (formed P a.1 w me, a.2) else (a.1, a.2 ++ [w]))
    rw [sweep_cons]
    split_ifs at h1 h2 h3 h4 ⊢
    · obtain ⟨g1, g2, g3⟩ := formed_rest (m := a.1) (me := me) (local_bit (hp.nodes w hw.1) hw.2)
      exact ⟨h1.trans g1, h2.trans g2, fun u e => (h3 u e).trans (g3 u e), h4.trans (List.Sublist.append_left (List.sublist_cons_self ..) _)⟩
    · exact ⟨h1, h2, h3, by simpa using h4⟩
theorem formable_more {w : ℕ} (f : Formable P m w me) (g : More m m') : Formable P m' w me := by
  unfold Formable at f ⊢
  split at f
  · exact fun k => g.values w (f k)
  · exact ⟨fun a t => ⟨g.points a (f.1 a t).1, fun k => g.values a ((f.1 a t).2 k)⟩, fun u t => g.publics u (f.2 u t)⟩
theorem formed_more {w : ℕ} (f : Formed P me m w) (g : More m m') : Formed P me m' w := ⟨g.points w f.1, fun k => g.values w (f.2 k)⟩
/-- In a rising list, a wire is formed if it can be once the chosen wires before it are. -/
theorem sweep_all (hp : Plain P) (T : ℕ → Prop) (l : List ℕ) (hl : ∀ w ∈ l, w < P.nodes.val.length ∧ Local (node P w).op)
    (so : l.Pairwise (· < ·)) (a : Mem × List ℕ) (b : Batch.Proof.Safe.Bits P a.1)
    (hT : ∀ w ∈ l, T w → ∀ m', More a.1 m' → (∀ u ∈ l, T u → u < w → Formed P me m' u) → Formable P m' w me) :
    ∀ w ∈ l, T w → Formed P me (sweep P me l a).1 w := by
  induction l generalizing a with
  | nil => simp
  | cons w l ih =>
    have hw := hl w List.mem_cons_self
    have hl' : ∀ u ∈ l, u < P.nodes.val.length ∧ Local (node P u).op := fun u t => hl u (List.mem_cons_of_mem _ t)
    obtain ⟨lt, so'⟩ := List.pairwise_cons.1 so
    rw [sweep_cons]
    split_ifs with f
    · obtain ⟨g, fo⟩ := formed_grows (σ := 0) hp hw.1 hw.2 b f
      intro u t tu
      rcases List.mem_cons.1 t with rfl | t
      · exact formed_more fo (form_pass (σ := 0) (me := me) hp l hl' _ a.2 (g.bits b)).1.toMore
      · refine ih hl' so' (_, a.2) (g.bits b) (fun v hv tv m' mo pre => hT v (List.mem_cons_of_mem _ hv) tv m' (g.toMore.trans mo) ?_) u t tu
        intro z hz tz l'
        rcases List.mem_cons.1 hz with rfl | hz
        · exact formed_more fo mo
        · exact pre z hz tz l'
    · have nt : ¬ T w := fun tw => f (hT w List.mem_cons_self tw a.1 (.refl _) fun z hz _ l' => by
        rcases List.mem_cons.1 hz with rfl | hz
        · omega
        · have := lt z hz; omega)
      intro u t tu
      rcases List.mem_cons.1 t with rfl | t
      · exact absurd tu nt
      · refine ih hl' so' (a.1, a.2 ++ [w]) b (fun v hv tv m' mo pre => hT v (List.mem_cons_of_mem _ hv) tv m' mo ?_) u t tu
        intro z hz tz l'
        rcases List.mem_cons.1 hz with rfl | hz
        · exact absurd tz nt
        · exact pre z hz tz l'

theorem form_mem (x : Party) : x.form.mem = (sweep x.plan x.me x.waiting[x.done]! (x.mem, [])).1 := rfl
theorem form_waiting (x : Party) : x.form.waiting = x.waiting.set x.done (sweep x.plan x.me x.waiting[x.done]! (x.mem, [])).2 := rfl
theorem Ok.waits (h : Ok x) : x.waiting[x.done]! ∈ x.waiting ∧ ∀ w ∈ x.waiting[x.done]!, w < x.plan.nodes.val.length ∧ Local (node x.plan w).op := by
  have wa := h.at.2.1
  have lt : x.done < x.waiting.length := by rw [wa.1]; have := h.good.1.2.2.2; omega
  exact ⟨bang_mem lt, wa.2.1 _ (bang_mem lt)⟩
theorem Ok.more (h : Ok x) : More x.mem x.form.mem := (form_pass (σ := 0) (me := x.me) h.plain _ h.waits.2 x.mem [] h.at.1.bits).1.toMore
theorem form_next (h : Ok x) : Next x x.form := by
  obtain ⟨h1, h2, h3, h4⟩ := sweep_rest (me := x.me) h.plain _ h.waits.2 (x.mem, [])
  rw [← form_mem] at h1 h2 h3
  refine ⟨⟨h.W, ⟨h.good.1, ?_⟩, ⟨fun l hl => ?_, fun p a b u hu => h1 ▸ h.extra.voids p a b u hu, fun p a t b c d => h2 ▸ h.extra.loose p a t b c d,
    fun s => by rcases s with s | s <;> cases h.ready.symm.trans s⟩, ⟨fun w c i => (h3 w i.2.1).symm ▸ h.sized.values w c i,
    fun u c i => h1 ▸ h.sized.publics u c i, h.sized.weights⟩, h.ready, h.prepares⟩, form_still x, h.more⟩
  · rw [show x.form.stage = .Ready from h.ready]
    exact form_at h.good.1 h.at
  · rcases List.mem_or_eq_of_mem_set (form_waiting x ▸ hl) with hl | rfl
    · exact h.extra.sorted l hl
    · exact (h.extra.sorted _ h.waits.1).sublist (by simpa using h4)
/-- The chosen sums of this round are formed, if each can be once the chosen ones before it are. -/
theorem form_chosen (h : Ok x) (T : ℕ → Prop) (hT : ∀ w, T w → w < x.plan.nodes.val.length → Local (node x.plan w).op → ∀ m', More x.mem m' →
    (∀ u ∈ x.waiting[x.done]!, T u → u < w → Formed x.plan x.me m' u) → Formable x.plan m' w x.me) {w : ℕ} (hw : w < x.plan.nodes.val.length)
    (lo : Local (node x.plan w).op) (r : (node x.plan w).ready.val = x.done) (t : T w) : Formed x.plan x.me x.form.mem w := by
  rcases h.at.2.1.2.2 w hw lo r.ge (r ▸ h.good.1.2.2.2) with c | c
  · exact sweep_all h.plain T _ h.waits.2 (h.extra.sorted _ h.waits.1) (x.mem, []) h.at.1.bits
      (fun u hu tu => hT u tu (h.waits.2 u hu).1 (h.waits.2 u hu).2) w (r ▸ c) t
  · exact formed_more c h.more
/-- A sum of bits whose operands are there is formed. -/
theorem form_formable (h : Ok x) {w : ℕ} (hw : w < x.plan.nodes.val.length) (lo : Local (node x.plan w).op)
    (r : (node x.plan w).ready.val = x.done) (f : Formable x.plan x.mem w x.me) : Formed x.plan x.me x.form.mem w :=
  form_chosen h (· = w) (fun _ e _ _ _ g _ => e ▸ formable_more f g) hw lo r rfl
theorem operand_feeds {w a : ℕ} (h : NodeOk P w) (low : ∀ b, (node P w).op ≠ .Low b) (ha : a ∈ operands (node P w).op) : Feeds P w a := by
  obtain ⟨-, -, -, -, h⟩ := h
  revert h ha low
  cases (node P w).op <;> simp only [operands, List.mem_cons, List.not_mem_nil, or_false, List.mem_map, IsEmpty.forall_iff, implies_true]
  case Low => exact fun c => (c _ rfl).elim
  case Pick => rintro - ⟨b, hb, rfl⟩ h; exact h.2.2.2.2.2.2.1 b hb
  · rintro - ⟨b, hb, rfl⟩ h; exact (h.2.2 b hb).1
  · rintro - (rfl | rfl) h; exacts [h.2.1.1, h.2.2.1]
  · rintro - rfl h; exact h.2.1
  · rintro - rfl h; exact h.2.1.1
  · rintro - rfl h; exact h.2.1.1
  · rintro - ⟨b, hb, rfl⟩ h; exact (h.2.2 b hb).1
theorem read_operand {w a : ℕ} (hw : w < P.nodes.val.length) (ha : a ∈ operands (node P w).op) : (node P w).ready.val ≤ lastRead P a := by
  refine le_lastRead ?_
  simp only [readers, List.mem_append, List.mem_flatMap, List.mem_range]
  exact .inl (.inl (.inl ⟨w, hw, .inl (List.mem_map.2 ⟨a, ha, rfl⟩)⟩))
/-- A wire of bits that stands by now is due, or it is a sum of this round. -/
theorem due_or_local {w d : ℕ} (r : (node P w).ready.val ≤ d) (g : (node P w).op = .Given → (node P w).ready.val < d) :
    Batch.Proof.Safe.Due P d d w ∨ Local (node P w).op ∧ (node P w).ready.val = d := by
  rcases Nat.lt_or_eq_of_le r with l | e
  · exact .inl (.inl l)
  by_cases lo : Local (node P w).op
  · exact .inr ⟨lo, e⟩
  cases o : (node P w).op <;> rw [o] at lo <;> simp only [Local, not_true] at lo
  · exact .inl (.inr (.inr ⟨_, _, .inl o⟩))
  · exact .inl (.inr (.inr ⟨_, _, .inr o⟩))
  · exact .inl (.inl (g o))
  · exact .inl (.inr (.inl ⟨o, r⟩))
/-- After round 0, all outputs that stand by now are formed, if the public coefficients are there. -/
theorem form_all (h : Ok x) (d : 1 ≤ x.done)
    (early : ∀ w < x.plan.own_wires.val, ((node x.plan w).op = .Given → (node x.plan w).ring = .Bit → (node x.plan w).ready.val = 0) ∧
      (∀ U, (node x.plan w).op = .OfSet U → (node x.plan w).ready.val = 0) ∧ ∀ a, (node x.plan w).op = .Low a → (node x.plan w).ready.val = 0)
    (pub : ∀ w < x.plan.own_wires.val, ∀ u ∈ coefficients (node x.plan w).op, (x.mem.publics u).There)
    (src : ∀ w < x.plan.own_wires.val, ∀ a ∈ operands (node x.plan w).op, Free x.plan a)
    {w : ℕ} (ho : w < x.plan.own_wires.val) (f : Free x.plan w) (b : (node x.plan w).ring = .Bit) (o : (node x.plan w).output = true)
    (r : (node x.plan w).ready.val ≤ x.done) : (x.form.mem.points w).There := by
  have M := h.at.1
  rcases due_or_local r fun g => by have := (early w ho).1 g b; omega with c | c
  · have := read_own f.1
    have := rounds_lt h.W h.plain
    have := h.good.1.2.2.2
    rw [if_neg (by simp [o])] at *
    exact h.more.points w (M.points h.prepares w f c (by omega))
  refine (form_chosen h (fun u => u < x.plan.own_wires.val ∧ (node x.plan u).ready.val = x.done) ?_ f.1 c.1 c.2 ⟨ho, c.2⟩).1
  intro u ⟨uo, ur⟩ un ul m' mo pre
  unfold Formable
  split
  · rename_i U e
    have := (early u uo).2.1 U e; omega
  refine ⟨fun a ha => ?_, fun p hp => mo.publics p (pub u uo p hp)⟩
  obtain ⟨lt, ab, ar, ak⟩ := operand_feeds (h.plain.nodes u un) (fun b e => by have := (early u uo).2.2 b e; omega) ha
  have an : a < x.plan.nodes.val.length := lt.trans un
  suffices Formed x.plan x.me m' a from ⟨this.1, fun k => this.2 (ak _ k)⟩
  rcases due_or_local (d := x.done) (ur ▸ ar) fun g => by have := (early a (lt.trans uo)).1 g ab; omega with c | c
  · have fr := src u uo a ha
    exact formed_more ⟨M.points h.prepares a fr c (ur ▸ read_operand un ha), M.values a fr c⟩ mo
  · rcases h.at.2.1.2.2 a an c.1 c.2.ge (c.2 ▸ h.good.1.2.2.2) with t | t
    · exact pre a (c.2 ▸ t) ⟨lt.trans uo, c.2⟩ lt
    · exact formed_more t mo

end Refine.NunatakCores.Prep.Sound
