import MoulinHelped.Proof.LinkFindTotalLive
import MoulinHelped.Proof.LinkStepAll
open MoulinMajority MoulinHelped.Packed
noncomputable section
namespace MoulinHelped.ByteBlame.Finding.Total
open Classical Finset Shared.Games Moulin.Proof Common MoulinHelped.Linking MoulinHelped.Linking.Place MoulinHelped.ByteBlame.Road
open Common.Hop (avg_le_avg fixed_map fixed_pure val_ret val_draw val_ask)
open Common.Hop.Key (avg_bind' avg_comm avg_const avg_mono avg_map)
open Common.Hop (val)
open scoped ENNReal
variable {G : Setup} {k : Kit G} {g : Fixed} {I : SessionId G} {T : Table G} {x : Vault G} {σ : Place.Half G} {e : ℕ}
variable {l : Link G} {c : Broadcast G} {p : Private G} {z : GameState G} {s : HiddenStore G} {a : PrepRun G} {D : Pts → Table G}

def bodyAt (z : GameState G) (a : PrepRun G) (l : Link G) (c : Broadcast G) (T : Table G) (nm : Named G) : Message G :=
  (second a.transcript.task a.party).body (holds z a c (refill l T nm))
theorem first_law (h : l.runBelow = .inl e) (n : l.n = 1) (B : Born z) (ha : z.1.runs[e]? = some a) (w : a.wait.isSome) (n0 : a.transcript.past = []) (s : HiddenStore G) :
    ∃ (ν : PMF (List (Party G × PairStreams × PairStreams) × HiddenStore G)) (K : _), ∀ f, (∀ a, f e a = a) → ∀ t H,
    rr (β := Response G) k g (.step l c p) (Vault.answer true (.step l c p)) (remapZ f z, s, t) H = avg ν fun y =>
      avg (if t.lookup (ridOf l.task c) = none then (unif (Table G)).map fun T => (ridOf l.task c, T) :: t else .pure t) fun t' =>
        H (.sent (bodyAt z a l c (tab t' (ridOf l.task c)) (y.1.lookup ·)), remapZ f (once' z e a c (refill l (tab t' (ridOf l.task c)) (y.1.lookup ·))
          (bodyAt z a l c (tab t' (ridOf l.task c)) (y.1.lookup ·)) K), y.2, t') := by
  obtain ⟨ν, sup, hν⟩ := secs_law (k := k) (g := g) (x := .step l c p) (Step.secs_mapM (Q := fun j b => b.1 = j) (f := pairArcs l)
    ((others l).filter fun j => l.n = 1 ∧ (¬ true ∨ j ∈ G.corrupt ∨ j ∈ l.apart)) fun j => Step.Secs.seq (Step.secs_arc ..) (Step.secs_arc ..) fun _ _ => rfl) s
  obtain ⟨K, hK⟩ := heed_first (g := g) (c := c) (p := p) B ha w n0
  refine ⟨ν, K, fun f hf t H => ?_⟩
  have fl (y) (m : y ∈ ν.support) (T) : filledAt l T (y.1.lookup ·) = refill l T (y.1.lookup ·) := by
    funext j
    have u := Step.lookup_ne_none (sup y m) j
    simp only [List.mem_filter, n, true_and, not_true, false_or, decide_eq_true_eq] at u
    unfold filledAt refill; beta_reduce
    by_cases o : j ∈ others l
    · by_cases q : Linking.Placed l j
      · rw [not_not.1 (mt u.1 fun v => v.2.elim q.1 q.2), if_pos ⟨n, o⟩, if_pos ⟨o, q⟩]; rfl
      · rw [if_neg (c := _ ∧ Linking.Placed l j) fun v => q v.2]
        obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 (u.2 ⟨o, by unfold Linking.Placed at q; tauto⟩)
        rw [hb]; rfl
    · rw [if_neg fun v => o v.2, if_neg fun v => o v.1, Option.or_none]
  simp only [step_eq h, not_true, and_false, if_false, LawfulMonad.pure_bind, rr_bind] at hν ⊢
  simp only [hν]
  simp only [rr_reply, heed_remap hf, hK, n, true_and, avg_const]
  exact le_antisymm (avg_le_avg fun y m => by simp only [fl y m]; rfl) (avg_le_avg fun y m => by simp only [fl y m]; rfl)
theorem body_shift (hG : G.Ok) (b : Batch l.task) (m : Moving l.task D) (ap : l.apart = []) (hs : a.party = l.party) (ht : a.transcript.task = l.task)
    (hC : a.party ∈ (a.transcript.task.parties ∪ a.transcript.task.receivers) \ G.corrupt) (x nm) : bodyAt z a l c (T + D x) nm = bodyAt z a l c T nm := by
  have al (T) : Step.Alike l.task l.party (holds z a c (refill l T nm)) ((crew l.task (fun _ => nm) (fun _ => a.own.1.received) a.own.2).holds T l.party) :=
    alike_crew (nm := fun _ => nm) (hd := fun _ => a.own.1.received) ap _ fun j u => if_pos u
  have same {o o'} (u : Step.Alike l.task l.party o o') : (second l.task l.party).body o = (second l.task l.party).body o' := by
    unfold second Find.dealSent; split_ifs with c
    exacts [by simp only [Step.entry_eq hG b.1 u], by simp only [Step.pack_entry c u, Step.pack_toldCovers c u]]
  rw [hs, ht, b.old.new, union_empty] at hC
  rw [bodyAt, bodyAt, hs, ht, same (al _), same (al _)]
  exact m.blind x _ (crew_keyed _ _) T _ hC
theorem once_spin {F : Firsts G} (new : ∀ y ∈ F, y.1 ≠ e) (T₀ nm b K) : remapZ (spin F I T) (once' z e a c (refill l T nm) b K) =
    remapZ (spin ((e, I, l) :: F) I T) (once' z e a c (refill l T₀ nm) b K) := by
  simp only [remapZ, remap, once']
  congr 2
  refine List.ext_getElem? fun e' => ?_
  simp only [List.getElem?_mapIdx, List.getElem?_set]
  split_ifs with u
  · subst u
    have : sel F I e = none := by
      simp only [sel, Option.map_eq_none_iff, List.find?_eq_none, decide_eq_true_eq]; exact fun y m v => new y m v.1
    rw [Option.map_some, Option.map_some, spin_none this]; simp [spin, sel, renamed, refill_refill]
  · rfl
  · congr 1; funext a'; simp only [spin, sel]; rw [List.find?_cons_of_neg (by simpa using fun v => (u v).elim)]
theorem after_first {μ : Watch G} {t t₁ s₁ nm b K} (h : l.runBelow = .inl e) (n : l.n = 1) (ha : z.1.runs[e]? = some a) (n0 : a.transcript.past = [])
    (tb : t₁ = t ∧ (t.lookup (ridOf l.task c)).isSome ∨ ∃ T, t₁ = (ridOf l.task c, T) :: t) :
    After ((z, s, t), μ) (.step l c p) (.sent b, (once' z e a c nm b K, s₁, t₁), μ.note z s (.step l c p) (.sent b)) := by
  refine ⟨rfl, .set ha rfl ⟨rfl, rfl⟩ (.inr (by simp [n0])), tb.imp (fun u => ⟨.inl u.1, ?_⟩) fun ⟨T, u⟩ => ⟨e, l, c, T, ⟨p, rfl, h, n⟩, u⟩, ?_, nofun⟩
  · rintro _ _ _ ⟨_, ⟨⟩, -⟩; exact u.2
  · rintro _ _ _ _ ⟨⟩ v b hb b' hb'
    cases h.symm.trans v; cases ha.symm.trans hb
    have := get_set (a' := { a with transcript := ⟨a.transcript.task, [c]⟩, wait := some K, own := (⟨nm, a.own.1.received, ∅⟩, a.own.2)
                                    log := (second a.transcript.task a.party, b) :: a.log }) ha ha
    rw [if_pos rfl] at this; cases this.symm.trans hb'
    exact ⟨.inr (by simp [n0]), fun _ => by simp [n0]⟩
theorem avg_shift (f : Table G → ℝ≥0∞) : avg (unif (Table G)) f = avg (unif (Table G)) fun T => avg (unif Pts) fun x => f (T + D x) := by
  rw [avg_comm]
  refine (avg_const (unif Pts) _).symm.trans (congrArg _ (funext fun x => ?_))
  rw [← avg_map (unif (Table G)) (· + D x) f]; exact congrArg (avg · f) (unif_equiv (Equiv.addRight (D x))).symm
theorem flag_or (b : Bool) (P : Prop) [Decidable P] : flag ((b || decide P) = true) ≤ flag (b = true) + flag P := by
  cases b <;> by_cases P <;> simp [flag, *]
theorem nu_rare (hG : G.Ok) (i : Inv σ) (L : Live e I σ) (m : Moving I.1 D) (see : See) (l : Link G) (h : RoundLog G)
    (Q : Pts → Prop) (hQ : ∀ x, Q x → ∀ j ∈ I.1.parties \ G.corrupt, ∃ y ∈ σ.2.firsts, y.2.1 = I ∧ y.2.2.party = j) :
    avg (unif Pts) (fun x => flag (Q x ∧ Find.Few I.1 ∧ Find.BadOf I.1 (Find.totalsOf I.1
      (Finding.ownAt (reset I (T + D x) σ).1.1 see l h (runOf' σ.2.firsts I))))) ≤ eps := by
  by_cases cover : ∀ j ∈ I.1.parties \ G.corrupt, ∃ y ∈ σ.2.firsts, y.2.1 = I ∧ y.2.2.party = j
  swap; · exact (avg_mono _ fun x => (if_neg fun u => cover (hQ x u.1)).le).trans ((avg_const ..).le.trans zero_le)
  let S := crew I.1 (fun j => (σ.1.1.1.runs[runOf' σ.2.firsts I j]?).elim (fun _ => none) (·.own.1.named)) (handedAt l.task h) 0
  refine (avg_mono _ fun x => ?_).trans (m.rare S (crew_keyed _ _) T)
  have al (j) (hj : j ∈ I.1.parties \ G.corrupt) : Step.Alike I.1 j (Finding.ownAt (reset I (T + D x) σ).1.1 see l h (runOf' σ.2.firsts I) j) (S.holds (T + D x) j) := by
    obtain ⟨y₀, m₀, u₀⟩ := cover j hj
    replace hj := (mem_sdiff.1 hj).2
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨y₀, m₀, decide_eq_true u₀⟩ :
      (σ.2.firsts.find? fun y => y.2.1 = I ∧ y.2.2.party = j).isSome)
    have my := List.mem_of_find?_eq_some hy; have uy := List.find?_some hy; simp only [decide_eq_true_eq] at uy
    have E : runOf' σ.2.firsts I j = y.1 := by rw [runOf', hy]; rfl
    obtain ⟨y', hy'⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨y, my, decide_eq_true ⟨rfl, uy.1⟩⟩ :
      (σ.2.firsts.find? fun w => w.1 = y.1 ∧ w.2.1 = I).isSome)
    have uy' := List.find?_some hy'; simp only [decide_eq_true_eq] at uy'
    obtain rfl := i.once _ (List.mem_of_find?_eq_some hy') y my uy'.1
    obtain ⟨t1, a, ha, -⟩ := i.ent _ my
    have al := alike_crew (l := y'.2.2) (T := T + D x) (nm := fun j => (σ.1.1.1.runs[runOf' σ.2.firsts I j]?).elim (fun _ => none) (·.own.1.named))
      (hd := handedAt l.task h) (d := 0) (L.each _ my uy.1).1 (fun _ => 0) fun _ _ => rfl
    rw [← t1, uy.1, uy.2] at al
    have e : (Finding.ownAt (reset I (T + D x) σ).1.1 see l h (runOf' σ.2.firsts I) j) = ⟨fun i' => (refill y'.2.2 (T + D x)
        ((σ.1.1.1.runs[runOf' σ.2.firsts I j]?).elim (fun _ => none) (·.own.1.named)) i').getD 0, handedAt l.task h j, 0⟩ := by
      unfold ownAt; congr 1; funext i'
      rw [if_pos hj, named, reset_get, E, show σ.1.1.1.runs[y'.1]? = some a from ha, Option.map_some, spin, sel, hy']; rfl
    rw [e]; exact al
  have e : Find.totalsOf I.1 (Finding.ownAt (reset I (T + D x) σ).1.1 see l h (runOf' σ.2.firsts I)) = Find.totalsOf I.1 (S.holds (T + D x)) := by
    unfold Find.totalsOf; split_ifs with c
    · funext b n
      exact congrArg (fun v : Vals => (v n).1) (Step.through_congr fun j mj =>
        Step.points_eq hG L.batch.1 (al j (Find.core_plain L.batch.old.new mj).2) _ _)
    · funext b n
      have (b) (e : ℕ) : through G.point (Packed.core I.1 b) (Packed.pointsOf I.1 (Finding.ownAt (reset I (T + D x) σ).1.1 see l h (runOf' σ.2.firsts I)) b) e =
          through G.point (Packed.core I.1 b) (Packed.pointsOf I.1 (S.holds (T + D x)) b) e :=
        Step.through_congr fun j mj => Step.pack_points c (al j (Find.core_mem mj).2) b
      simp only [values, this]
  exact flag_le fun u => e ▸ u.2
end MoulinHelped.ByteBlame.Finding.Total
