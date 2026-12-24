import EarnedProperties.Keygen.Proof.Run
import EarnedProperties.Proof.Count
import RimeEarned.Keygen.Main
/-! # The union over parties, the counts of calls and the bounds -/
noncomputable section
namespace EarnedProperties.Seeds
open Classical Finset Function Common RimeCapped RimeCapped.Counts
open RimeCapped.Keygen RimeEarned RimeEarned.Keys
open scoped ENNReal
variable {ρ : Row} {pr : Price} {S : Samplers ρ} {W : World ρ.T} {D : RimeCapped.Draws ρ} {R₀ : ℕ} {i : Fin ρ.T} {α : Type} {cp e : ℕ} {w : RimeCapped.Win}
  {C₀ : Finset (Fin ρ.T)} {A : Attacker (Form pr S W D W)}

/-! ## The union -/
theorem lazy_worth {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (p : Prog Z V Bool) :
    lazy ν p (fun _ => none) true = worth ν ((· = true) <$> p) fun _ => none := by
  rw [worth, mean_lawWith_map, RimeCapped.lazy_eq_ro, ← mean_ind_eq, mean_map]
variable (C₀ A) in
def playWith (new : State (Form pr S W D W) → Rime.Dig → Bytes → Bytes → Prop) : X (Form pr S W D W) Prop := do
  let seed ← sample (unif (Fin ρ.T → Key)); let vk ← each ρ.T fun l => keyOf (seed l)
  (A vk).serve answer (fresh C₀ seed vk) >>= fun r => (· = true) <$> ending new r.1 r.2
theorem game_eq (c) : (game _ R₀ c C₀ e).chance A = (worth Ora.law (playWith C₀ A fun s g msg y => #(s.clear R₀ c g msg y)ᶜ ≤ e) fun _ => none).toReal := by
  rw [game, Hop.chance_on, lazy_worth, Hop.play, playWith]
  simp only [_root_.map_bind, LawfulMonad.bind_assoc, pure_bind]
  rfl
theorem chance_eq : chance R₀ cp w C₀ e A =
    (worth Ora.law (playWith C₀ A fun s g msg y => #(s.clear R₀ (won cp w) g msg y)ᶜ ≤ e) fun _ => none).toReal := game_eq _
theorem covered : Covered (ρ.T - e) C₀ᶜ (playWith C₀ A fun s g msg y => #(s.clear R₀ (won cp w) g msg y)ᶜ ≤ e)
    fun i => playWith C₀ A fun s g msg y => i ∈ s.clear R₀ (won cp w) g msg y := by
  have any {α : Type} (d : X (Form pr S W D W) α) : Leaves (fun _ => True) d := leaves_all (fun _ => trivial) d
  refine .bind (any _) fun seed _ => .bind (any _) fun vk _ => ?_
  rcases isEmpty_or_nonempty (Fin ρ.T) with n | ⟨⟨j⟩⟩
  · intro ν T
    have : ρ.T = 0 := (Fintype.card_fin _).symm.trans Fintype.card_eq_zero
    simp [this]
  refine .bind (Counts.leaves_serve (I := fun s : State (Form pr S W D W) => C₀ ⊆ s.fallen)
    (fun m s h => leaves_mono (answer_keeps (i := j) m s) fun _ z => h.trans z.1) _ (Subset.refl _)) fun r h => ?_
  simp only [ending]
  cases r.2.description with
  | none => exact .pure nofun
  | some p =>
    simp only [Option.elim_some, _root_.map_bind]
    refine .bind (any _) fun g _ => ?_
    cases g with
    | none => exact .pure nofun
    | some g =>
      simp only [Option.elim_some, verdict_true]
      refine .bind (any _) fun a _ => .pure fun z => ?_
      obtain ⟨l, x, hx, c⟩ := z
      refine ⟨r.2.clear R₀ (won cp w) g.gid _ x, ?_, fun k hk => ⟨mem_compl.2 fun q => (mem_clear.1 hk).1 (h q), l, x, hx, hk⟩⟩
      have : _ = ρ.T := (card_add_card_compl (r.2.clear R₀ (won cp w) g.gid (format r.1.ctx r.1.msg) x)).trans (Fintype.card_fin _)
      omega
/-- A uniform vector with one place taken from another is uniform. -/
theorem mean_plant {n : ℕ} {K : Type} [Fintype K] [Nonempty K] (i : Fin n) (F : (Fin n → K) → ℝ≥0∞) :
    mean (unif (Fin n → K)) F = mean (unif (Fin n → K)) fun x => mean (unif (Fin n → K)) fun y => F (update y i (x i)) := by
  let swap : (Fin n → K) × (Fin n → K) → (Fin n → K) × (Fin n → K) := fun v => (update v.1 i (v.2 i), update v.2 i (v.1 i))
  have inv : Involutive swap := fun v => by simp [swap]
  rw [← mean_unif_prod fun v : (Fin n → K) × (Fin n → K) => F (update v.2 i (v.1 i)), ← mean_const (unif (Fin n → K)) (mean (unif (Fin n → K)) F),
    ← mean_unif_prod fun v : (Fin n → K) × (Fin n → K) => F v.2]
  exact (mean_unif_equiv inv.toPerm fun v => F v.2).symm
variable (R₀ i) in
def idents (seed : Fin ρ.T → Key) : X (Form pr S W D (alone W R₀ i)) (Fin ρ.T → Option W.identity.VK) := (fun xi l => (xi l).map fun x => (W.identity.gen x).1) <$>
  each ρ.T fun l => if Honest (G := At S W (alone W R₀ i)) l then (H (.identity (seed l))).run else pure none
variable (R₀ i cp w C₀ A) in
def below : X (Form pr S W D (alone W R₀ i)) Prop := do
  let seed ← sample (unif (Fin ρ.T → Key)); let known ← idents R₀ i seed
  (toStatic R₀ i C₀ A known).serve Keygen.answer ⟨seed, known, none, [], [], [], fun _ => RimeEarned.start⟩ >>= fun r =>
    (· = true) <$> Hops.ending _ (wonAt pr S _ D cp w i) r.1 r.2
theorem static_eq : static R₀ cp w C₀ A i = (worth Ora.law (below R₀ i cp w C₀ A) fun _ => none).toReal := by
  have : (Keygen.game _ (wonAt pr S _ D cp w i)).play (toStatic R₀ i C₀ A) = (do
      let seed ← sample (unif (Fin ρ.T → Key)); let known ← idents R₀ i seed
      (toStatic R₀ i C₀ A known).serve Keygen.answer ⟨seed, known, none, [], [], [], fun _ => RimeEarned.start⟩ >>= fun r =>
        Hops.ending _ (wonAt pr S _ D cp w i) r.1 r.2 : X (Form pr S W D (alone W R₀ i)) Bool) := by
    simp only [Game.play, Keygen.game, Hop.raise_lower, Hop.play, idents, bind_map_left]
    exact (LawfulMonad.bind_assoc ..).trans (congrArg _ (funext fun _ => LawfulMonad.bind_assoc ..))
  rw [static, Hop.chance_eq, this]
  refine congrArg ENNReal.toReal ((lazy_worth (V := Ora.Ans) Ora.law _).trans ?_)
  simp only [below, _root_.map_bind]
theorem ev_keyOf {c : World ρ.T} (T : Tab (Ora.Ans (T := Form pr S W D c))) (k : Key) : ev T ((keyOf (T := Form pr S W D W) k).via (across c)) =
    (T (.h (.identity k))).map fun x => (W.identity.gen x).1 := by
  rw [keyOf, via_map, via_call, across, ev_map, ev_map, ev_call, Option.map_map]; rfl
theorem served : worth Ora.law (playWith C₀ A fun s g msg y => i ∈ s.clear R₀ (won cp w) g msg y) (fun _ => none) ≤
    worth Ora.law (below R₀ i cp w C₀ A) fun _ => none := by
  rw [worth_across (c' := alone W R₀ i), playWith, via_bind, via_sample, worth_sample, mean_plant i, below, worth_sample]
  refine mean_mono _ fun seed _ => ?_
  simp only [toStatic, serve_seq, serve_sample, bind_map_left, LawfulMonad.bind_assoc]
  refine le_trans ?_ (Prog.Below.worth (.of_same (.sample_comm _ _ _)) _ _)
  rw [worth_sample]
  refine mean_mono _ fun other _ => ?_
  let Y (known : Fin ρ.T → Option W.identity.VK) : X (Form pr S W D W) (Fin ρ.T → W.identity.VK) := each ρ.T fun l => (known l).elim (keyOf (other l)) pure
  have eY (known : Fin ρ.T → Option W.identity.VK) : (each ρ.T fun l => (known l).elim ((keyOf (other l)).via (route R₀ i)) pure) = (Y known).via (route R₀ i) := by
    rw [via_each]; congr 1; funext l; cases known l <;> rfl
  simp only [eY, routed, bind_map_left, via_bind (p := each ..)]
  have F := Follows.replay (ν := Ora.law) (T := fun _ => none) (d := (each ρ.T fun l => keyOf (update other i (seed i) l)).via (across (alone W R₀ i)))
    (d' := idents R₀ i seed >>= fun known => (known, ·) <$> (Y known).via (across _)) (post := fun vk b _ => b.2 = vk ∧ b.1 i = some (vk i)) (dead := fun _ => False)
    (noDraw_via (noDraw_each fun _ _ => trivial) fun _ _ => trivial) fun vk T _ ev0 => .inr ?_
  · have := F (fun vk => ((A vk).serve answer (fresh C₀ (update other i (seed i)) vk) >>= fun r =>
      (· = true) <$> ending (fun s g msg y => i ∈ s.clear R₀ (won cp w) g msg y) r.1 r.2).via (across _))
      (fun b => ((fun r => (⟨dataAt _ r.1.recoveryData, r.1.ctx, r.1.msg, r.1.sig⟩ : Keygen.Forgery _)) <$> (A b.2).serve (layer R₀ i) (fresh C₀ other b.2)).serve
        Keygen.answer ⟨seed, b.1, none, [], [], [], fun _ => RimeEarned.start⟩ >>= fun r => (· = true) <$> Hops.ending _ (wonAt pr S _ D cp w i) r.1 r.2)
      (fun vk b T h => ?_) fun _ _ => False.elim
    · rw [via_bind]; simpa only [LawfulMonad.bind_assoc, bind_map_left] using this
    obtain ⟨known, vk'⟩ := b
    obtain ⟨z, h⟩ := h
    obtain rfl : vk = vk' := z.symm
    have := run_le seed known (other i) cp w (A vk) (s := fresh C₀ (update other i (seed i)) vk) (R₀ := R₀) ⟨update_self .., h, nofun⟩
    have e1 : abs (pr := pr) (S := S) (D := D) R₀ i seed known (other i) (fresh C₀ (update other i (seed i)) vk) =
        (fresh C₀ other vk, ⟨seed, known, none, [], [], [], fun _ => RimeEarned.start⟩) := by
      simp only [abs, fresh, low, blank, update_idem, update_eq_self, ite_self, Option.map_none, List.map_nil]
    rw [e1] at this
    exact this.worth _ _
  rw [via_each] at ev0
  have e0 (l) : (T (.h (.identity (update other i (seed i) l)))).map (fun x => (W.identity.gen x).1) = some (vk l) :=
    (ev_keyOf ..).symm.trans (ev_each.1 ev0 l)
  obtain ⟨x, hx, hv⟩ := Option.map_eq_some_iff.1 (update_self i (seed i) other ▸ e0 i)
  have e1 : ev T (idents (pr := pr) (S := S) (D := D) R₀ i seed) = some fun l => if l = i then some (vk i) else none := by
    rw [idents, ev_map, (ev_each (v := fun l => if l = i then some x else none)).2 fun l => ?_]
    · refine congrArg some (funext fun l => ?_)
      by_cases c : l = i <;> simp [c, hv]
    by_cases c : l = i
    · subst c
      rw [if_pos honest, if_pos rfl]
      exact (ev_lift _).trans (congrArg (Option.map some) ((ev_call _).trans hx))
    · rw [if_neg (by simpa [Honest] using c), if_neg c]; rfl
  refine ⟨(fun l => if l = i then some (vk i) else none, vk), ?_, rfl, if_pos rfl⟩
  rw [ev_bind, e1, Option.bind_some, ev_map, via_each, ev_each.2 fun l => ?_]; · rfl
  by_cases c : l = i
  · subst c; simp only [if_true]; rfl
  · simp only [c, if_false, Option.elim_none]
    have := e0 l
    rw [update_of_ne c] at this
    exact (ev_keyOf ..).trans this

/-! ## The calls of the layer -/
theorem act_cost (d : Option (Description (At S W W))) (k : Key) (x : Act (Form pr S W D W)) (v : Seat (Form pr S W D W)) : Hops.Cost (act d k i x v) (layerCalls ρ) := by
  have wd := width_le_two (S := S) (W := world W W) i
  have z : 0 ≤ layerCalls ρ := Nat.zero_le _
  cases x with
  | start =>
    rcases d with _ | p
    exacts [trivial, (Hops.cost_map _ (Hops.cost_start ..)).le (by unfold layerCalls; nlinarith)]
  | step m r =>
    simp only [act]; split
    · exact (Hops.cost_bind (Hops.cost_run (Hops.cost_inst ..)) fun o => Hops.cost_map _ (Hops.cost_elim (Hops.cost_run (Hops.cost_spill ..)) fun _ =>
        Hops.cost_pure _)).le (by simp only [Nat.max_zero]; unfold layerCalls; nlinarith)
    · trivial
  | recover r =>
    rcases d with _ | p
    · trivial
    exact (Hops.cost_bind (Hops.cost_run (Hops.cost_recover ..)) fun o => Hops.cost_map _ (Hops.cost_elim (Hops.cost_run (Hops.cost_opened ..)) fun _ =>
      Hops.cost_pure _)).le (by simp only [Nat.max_zero]; unfold layerCalls; nlinarith)
  | request n x =>
    rw [act]
    cases v.signers[n]? with
    | none => trivial
    | some y => exact (Hops.cost_map _ (Hops.cost_via (Keys.step_calls ..) (Hops.cost_held _))).le (by unfold layerCalls; omega)
  | away x => exact (Hops.cost_ite (Hops.cost_map _ (Hops.cost_away ..)) (Hops.cost_pure _)).le (by unfold layerCalls; simp; nlinarith)
section
variable {o : Call (Form pr S W D (alone W R₀ i)) → Bool} {k j : ℕ} (h : ∀ x, (o x).toNat ≤ if x.isOra then k else j)
include h
theorem route_calls {p : X (Form pr S W D W) α} {n : ℕ} (hp : Hops.Cost p n) : Law.Calls o (p.via (route R₀ i)) (k * n) :=
  Hop.calls_via hp fun _ => Law.calls_map.2 (Hop.calls_call _ ((h _).trans (Nat.mul_one k).ge))
theorem layer_calls (m : Move (Form pr S W D W)) (s : State (Form pr S W D W)) : Law.Calls o (layer R₀ i m s) (if m.isOra then k else j + k * layerCalls ρ) := by
  have one (x) (e : x.isOra = false) : Law.Calls o (call x : Above pr S W D R₀ i _) (j + k * layerCalls ρ) :=
    Hop.calls_call _ ((h x).trans (by rw [e]; exact le_self_add))
  cases m with
  | ora z => exact Law.calls_mono (route_calls h (Hops.cost_map _ (Hops.cost_call _))) (Nat.mul_one k).le
  | name p => exact Hop.calls_ite (Hop.calls_add (m := 0) (one _ rfl) fun _ => trivial) trivial
  | corrupt => trivial
  | act l x =>
    refine Hop.calls_ite (Law.calls_map.2 ?_) (Law.calls_mono (route_calls h (Hops.cost_map _ (Law.calls_mono (calls_serve_all
      (fun c _ => Law.calls_map.2 (Hop.calls_one c)) (act_cost (i := l) ..) _) (Nat.one_mul _).le))) le_add_self)
    cases x <;> first | exact one _ rfl | exact Law.calls_map.2 (one _ rfl)
end
theorem bounded {q N : ℕ} (b : Bounded A q N) : Keys.Bounded (toStatic R₀ i C₀ A) (calls ρ q N) N := by
  have all (o : Call (Form pr S W D (alone W R₀ i)) → Bool) (k j : ℕ) (h : ∀ x, (o x).toNat ≤ if x.isOra then k else j) (known) :
      Law.Calls o (toStatic R₀ i C₀ A known) (ρ.T * (k * 1) + (k * q + (j + k * layerCalls ρ) * N)) := by
    intro seed _
    refine Hop.calls_add (p := each ρ.T _) (Hop.calls_each fun l => ?_) fun vk => Law.calls_map.2 (calls_serve_two (layer_calls h) (b.1 vk) (b.2 vk) _)
    cases known l
    exacts [route_calls h (Hops.cost_map _ (Hops.cost_call _)), trivial]
  exact ⟨fun v => Law.calls_mono (all _ 1 0 (fun x => by cases x.isOra <;> simp) v) (by unfold calls; simp; omega),
    fun v => Law.calls_mono (all _ 0 1 (fun x => by cases x.isOra <;> simp) v) (by simp)⟩

/-! ## The claims -/
/-- The counts of a record rise at requests for Open and at copies alone. -/
theorem act_rises (d : Option (Description (At S W W))) (k : Key) (x : Act (Form pr S W D W)) (v : Seat (Form pr S W D W))
    (h : ∀ g, RimeEarned.Fixed.Inv pr (v.records g).1 (v.records g).2) : Leaves (fun r => ∀ g, RimeEarned.Fixed.Inv pr (r.2.records g).1 (r.2.records g).2 ∧
      Rise (match x with | .request _ y => y.isOpen | _ => false) ρ.K (v.records g).1.books.att (r.2.records g).1.books.att ∧
      Rise (match x with | .request _ y => y.isCopy | _ => false) 1 (v.records g).2.copies (r.2.records g).2.copies) (act d k i x v) := by
  have s0 {z z'} (g) : RimeEarned.Fixed.Inv pr (v.records g).1 (v.records g).2 ∧ Rise z ρ.K (v.records g).1.books.att (v.records g).1.books.att ∧
    Rise z' 1 (v.records g).2.copies (v.records g).2.copies := ⟨h g, .inl rfl, .inl rfl⟩
  cases x with
  | start => rcases d with _ | p; exacts [s0, leaves_map (leaves_all (fun _ => s0) _)]
  | step m r => simp only [act]; split; exacts [leaves_bind (leaves_all (fun _ => leaves_map (leaves_all (fun _ => s0) _)) _), s0]
  | recover r => rcases d with _ | p; exacts [s0, leaves_bind (leaves_all (fun _ => leaves_map (leaves_all (fun _ => s0) _)) _)]
  | away x => rw [act]; split_ifs; exacts [leaves_map (leaves_all (fun _ => s0) _), s0]
  | request n x =>
    rw [act]
    cases v.signers[n]? with
    | none => exact s0
    | some y =>
      refine leaves_map (leaves_via (leaves_via (leaves_mono (RimeEarned.Fixed.keep x ({ (v.records y.1.gid).1 with key := y.1.key, gid := y.1.gid }, _) (h _))
        fun r z g => ?_)))
      by_cases e : g = y.1.gid
      · subst e; simpa only [update_self] using z
      · simpa only [update_of_ne e] using s0 g
theorem rationed : Rationed := fun ρ pr S W D C₀ seed vk B i R₀ o cp c1 c2 c3 _ orc t r hr => by
  let I (s : State (Form pr S W D W)) := ∀ l g, RimeEarned.Fixed.Inv pr ((s.seats l).records g).1 ((s.seats l).records g).2
  have s0 : I (fresh C₀ seed vk) := fun _ _ => RimeEarned.Fixed.inv_start
  have all (g) (m : Move (Form pr S W D W)) (s) (h : I s) : Leaves (fun r => I r.2 ∧ Rise (starts i m) 1 (s.seats i).runs.length (r.2.seats i).runs.length ∧
      Rise (opens i m) ρ.K ((s.seats i).records g).1.books.att ((r.2.seats i).records g).1.books.att ∧
      Rise (copies i m) 1 ((s.seats i).records g).2.copies ((r.2.seats i).records g).2.copies) (answer m s) := by
    cases m with
    | ora => exact leaves_map (leaves_all (fun _ => ⟨h, .inl rfl, .inl rfl, .inl rfl⟩) _)
    | name p => rw [answer]; split_ifs <;> exact ⟨h, .inl rfl, .inl rfl, .inl rfl⟩
    | corrupt l => exact ⟨h, .inl rfl, .inl rfl, .inl rfl⟩
    | act l x =>
      refine leaves_map (leaves_mono (leaves_logged _ (leaves_and (act_keeps (i := l) s.description (s.seed l) (s.seats l) x)
        (act_rises (i := l) s.description (s.seed l) x (s.seats l) (h l))) _) fun r k => ⟨fun l' g' => ?_, ?_⟩)
      · by_cases e : l' = l
        · subst e; simpa only [update_self] using (k.2 g').1
        · simpa only [update_of_ne e] using h l' g'
      by_cases e : i = l
      swap; · simp only [update_of_ne e]; exact ⟨.inl rfl, .inl rfl, .inl rfl⟩
      subst e
      simp only [update_self, k.1.2.2]
      have := (k.2 g).2
      cases x with
      | start => exact ⟨by cases s.description <;> simp [Rise, grow, starts], this⟩
      | request n x => exact ⟨.inl rfl, by simpa [opens, copies] using this⟩
      | _ => exact ⟨.inl rfl, this⟩
  refine ⟨(rises (I := I) (μ := fun s => (s.seats i).runs.length) (fun m s h => leaves_mono (all 0 m s h) fun _ z => ⟨z.1, z.2.1⟩)
    c1 s0 rfl orc t r hr).trans_eq (Nat.one_mul _), fun g => ⟨rises (I := I) (μ := fun s => ((s.seats i).records g).1.books.att)
      (fun m s h => leaves_mono (all g m s h) fun _ z => ⟨z.1, z.2.2.1⟩) c2 s0 rfl orc t r hr, ?_⟩⟩
  exact (rises (I := I) (μ := fun s => ((s.seats i).records g).2.copies) (fun m s h => leaves_mono (all g m s h) fun _ z => ⟨z.1, z.2.2.2⟩) c3 s0 rfl
    orc t r hr).trans_eq (Nat.one_mul _)
theorem plain : Plain := fun ρ pr S W D R R₀ o cp w C₀ e A hK h => by
  rw [game_eq, chance_eq]
  refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (worth_le_one _ _)) (Prog.Below.worth ?_ _ _)
  refine .right _ fun seed => .right _ fun vk σ g t => ?_
  simp only [mean_lawWith_seq]
  refine mean_mono _ fun r hr => (?_ : Prog.Below _ _) σ g r.2
  have key i := rationed ρ pr S W D C₀ seed vk (A vk) i R₀ o cp (h vk i).1 (h vk i).2.1 (h vk i).2.2 σ g t r hr
  simp only [ending]
  cases r.1.2.description with
  | none => exact .refl _
  | some p =>
    simp only [Option.elim_some, _root_.map_bind]
    refine .right _ fun g' => ?_
    cases g' with
    | none => exact .refl _
    | some g' =>
      simp only [Option.elim_some, verdict_true]
      refine .right _ fun a => .pure fun ⟨l, x, hx, c⟩ => ⟨l, x, hx, (card_le_card (compl_subset_compl.2 fun j hj => ?_)).trans c⟩
      obtain ⟨a1, -, a3⟩ := mem_clear.1 hj
      exact mem_clear.2 ⟨a1, (key j).1, ⟨((key j).2 _).1.trans hK, ((key j).2 _).2⟩, a3⟩
theorem toStatic_holds : ToStatic := fun ρ pr S W D R₀ cp w C₀ e A => by
  refine ⟨?_, fun _ _ b _ => bounded b⟩
  rw [chance_eq]
  exact (toReal_covered (y := fun i => worth Ora.law (below R₀ i cp w C₀ A) fun _ => none) (fun _ => worth_le_one ..)
    ((covered _ _).trans (sum_le_sum fun i _ => served))).trans_eq (sum_congr rfl fun i _ => static_eq.symm)
theorem guess : Guess := fun ρ pr S W D R₀ cp w C₀ e A B he hB => by
  have h := le_factor (Nat.sub_pos_of_lt he) (toStatic_holds ρ pr S W D R₀ cp w C₀ e A).1 fun i hi => hB i (mem_compl.1 hi)
  rw [card_compl, Fintype.card_fin] at h
  refine ⟨h, fun z => ?_⟩
  have r := holding_ratio (N := ρ.T) (t := ρ.T - 1) (e := e) (by omega) (by omega)
  obtain ⟨k, hk⟩ : ∃ k, ρ.T - e = k + 1 := ⟨ρ.T - e - 1, by omega⟩
  obtain ⟨T, hT⟩ : ∃ T, ρ.T = T + 1 := ⟨ρ.T - 1, by omega⟩
  rw [show ρ.T - 1 - e = k by omega, hk, Nat.choose_succ_self_right] at r
  rw [z, card_empty, Nat.sub_zero, hk] at h
  rw [← r]
  convert h using 3
  rw [hT, Nat.add_sub_cancel, Nat.choose_succ_self_right]
theorem premises_at (h : Premises S W D) (l : R₀ ≤ W.qRun) : Premises S (world W (alone W R₀ i)) D :=
  ⟨h.piece, h.pair, h.samples, h.coins, notMem_erase _ _, h.sound, l.trans h.runs⟩
theorem withKeys : WithKeys := fun ρ κ F pr cp E D N S W h R₀ l w C₀ e A q n b key hk => by
  refine (toStatic_holds ρ pr S W D R₀ cp w C₀ e A).1.trans (sum_le_sum fun i _ => ?_)
  rcases hk with rfl | ⟨g, rfl⟩
  · exact (Keys.Main.withKeys ρ κ F pr cp E D N S _ (premises_at h l) _ _ n (bounded b) _ (.inl rfl)).1 w i (notMem_erase _ _)
  · exact (Keys.Main.withKeys ρ κ F pr cp E D N S _ (premises_at h l) _ _ n (bounded b) _ (.inr ⟨g, rfl⟩)).1 w i (notMem_erase _ _)
theorem noCheck : NoCheck := fun ρ κ U F hp pr cp E D N S W h R₀ l w C₀ e A q n b key hk =>
  (toStatic_holds _ pr S W D R₀ cp w C₀ e A).1.trans (sum_le_sum fun i _ =>
    Keys.Main.noCheckWithKeys ρ κ U F hp pr cp E D N S _ (premises_at h l) i (notMem_erase _ _) w _ _ n (bounded b) key hk)
end EarnedProperties.Seeds
