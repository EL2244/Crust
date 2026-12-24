import EarnedProperties.Keygen.Proof.Natural
import RimeCapped.Keygen.Proof.CountGame
/-! # The layer over the static game gives the answers of all parties, until the party below falls or passes R₀ runs -/
noncomputable section
namespace EarnedProperties.Seeds
open Classical Finset Function Common RimeCapped RimeCapped.Counts
open RimeCapped.Keygen RimeEarned RimeEarned.Keys
open scoped ENNReal
variable {ρ : Row} {pr : Price} {S : Samplers ρ} {W : World ρ.T} {D : Draws ρ} {c c' : World ρ.T} {R₀ : ℕ} {i : Fin ρ.T} {α : Type}

/-! ## The table under the other type -/
theorem ora_back (z : Ora (Form pr S W D c)) : oraAt c (oraAt c' z) = z := by
  rcases z with x | _ | _ | _ <;> try rfl
  cases x <;> first | rfl | (rename_i y; cases y <;> rfl)
theorem ora_law (z : Ora (Form pr S W D c)) : z.law = (oraAt c' z).law.map (cast (ora_ans c' z)) := by
  rcases z with x | _ | _ | _ <;> try exact (PMF.map_id _).symm
  cases x <;> first | exact (PMF.map_id _).symm | (rename_i y; cases y <;> exact (PMF.map_id _).symm)
theorem worth_across (p : X (Form pr S W D c) Prop) : worth Ora.law p (fun _ => none) = worth Ora.law (p.via (across c')) fun _ => none := by
  refine (worth_via (ν := Ora.law) (ν' := Ora.law) (g := across c') (fun T z => (T (oraAt c' z)).map (cast (ora_ans c' z))) (fun z T => ro_abs
    (abs := fun T z => (T (oraAt c' z)).map (cast (ora_ans c' z))) _ T rfl (fun v => funext fun y => ?_) (ora_law z)) p fun _ => none).symm
  by_cases e : y = z
  · subst e; simp only [update_self, Option.map_some]
  · rw [update_of_ne e, update_of_ne fun q => e ((ora_back y).symm.trans (q ▸ ora_back z))]

/-! ## One request to the party below -/
variable (seed : Fin ρ.T → Key) (known : Fin ρ.T → Option W.identity.VK)
variable (R₀ i) in
/-- The state of the static game. -/
def low (d : Option (Description (At S W W))) (v : Seat (Form pr S W D W)) : Keygen.State (Form pr S W D (alone W R₀ i)) :=
  ⟨seed, known, d.map (descAt _), v.away.map (descAt _), v.runs.map fun a => (i, a.map (runAt _)), v.signers.map (Prod.map (groupAt _) (heldAt _)),
    fun k => if k.2 = i then v.records k.1 else RimeEarned.start⟩
theorem honest : Honest (G := At S W (alone W R₀ i)) i := notMem_erase _ _
theorem root_at (x : Away (At S W c)) : (awayAt c' x).root = x.root.map (Sum.map (descAt c') id) := by
  cases x <;> first | rfl | (rename_i V _ _ _ _; cases V <;> rfl)
theorem routed (p : X (Form pr S W D W) α) (t) : (p.via (route R₀ i)).serve Keygen.answer t = (·, t) <$> p.via (across (alone W R₀ i)) := by
  rw [serve_via, ← serve_still]
  refine congrArg (fun h => Prog.serve h p t) (funext fun z => funext fun t => ?_)
  rw [route, serve_map, serve_call, across, Functor.map_map, Keygen.answer, Functor.map_map]
theorem act_down (d : Option (Description (At S W W))) (v : Seat (Form pr S W D W)) (hv : ∀ y ∈ v.signers, y.2.i = i) (x : Act (Form pr S W D W))
    (hx : x = .start → d = none ∨ v.runs.length < R₀) : (fun r => (r.1, low R₀ i seed known d r.2)) <$> (act d (seed i) i x v).via (across _) =
      (down R₀ i x).serve Keygen.answer (low R₀ i seed known d v) := by
  cases x with
  | start =>
    rw [down, serve_map, serve_call]
    rcases d with _ | p
    · rfl
    have l := (hx rfl).resolve_left nofun
    have b : Honest (G := At S W (alone W R₀ i)) i ∧ (low R₀ i seed known (some p) v).runs.length < R₀ ∧
        (i = i → (low R₀ i seed known (some p) v).runs.countP (·.1 = i) < R₀) :=
      ⟨honest, by simpa [low] using l, fun _ => List.countP_le_length.trans_lt (by simpa [low] using l)⟩
    refine Eq.trans ?_ (congrArg _ (if_pos b).symm)
    erw [← start_maps (c := W) (c' := alone W R₀ i)]
    simp only [act, Option.elim_some, via_map, Functor.map_map]
    congr 1; funext o
    cases o <;> simp [low, message_back]
  | step m r =>
    rw [down, serve_map, serve_call]
    rcases d with _ | p
    · rfl
    rcases e : v.runs[m]? with _ | _ | a
    · simp only [act, Keygen.answer, low, e, List.getElem?_map, Option.map_none, Option.map_some]; rfl
    · simp only [act, Keygen.answer, low, e, List.getElem?_map, Option.map_none, Option.map_some]; rfl
    simp only [act, Keygen.answer, low, e, List.getElem?_map, Option.map_some]
    erw [← step_maps (c := W) (c' := alone W R₀ i), ← spill_maps (c := W) (c' := alone W R₀ i)]
    simp only [via_bind, via_map, _root_.map_bind, bind_map_left, Functor.map_map]
    congr 1; funext o
    rcases o with _ | ⟨y, _ | z⟩ <;> simp [message_back, List.map_set, Function.comp_def]
  | recover r =>
    rw [down, serve_call]
    rcases d with _ | p
    · rfl
    simp only [act, Keygen.answer, low, Option.map_some, Option.elim_some, if_pos honest]
    erw [← recover_maps (c := W) (c' := alone W R₀ i), ← unboxed_maps (c := W) (c' := alone W R₀ i)]
    simp only [via_bind, via_map, _root_.map_bind, bind_map_left, Functor.map_map]
    congr 1; funext o
    cases o <;> simp
  | request n x =>
    rw [down, serve_call]
    rcases e : v.signers[n]? with _ | ⟨g, a⟩
    · simp only [act, Keygen.answer, low, e, List.getElem?_map, Option.map_none]; rfl
    obtain rfl : a.i = i := hv _ (List.mem_of_getElem? e)
    simp only [act, Keygen.answer, low, e, List.getElem?_map, Option.map_some, Prod.map_apply, Option.elim_some, via_map, Functor.map_map, via_via, groupAt, heldAt,
      if_true]
    congr 1
    · funext r
      congr 2; funext ⟨k, l⟩
      by_cases h : l = a.i
      · subst h; by_cases h' : k = g.gid <;> simp [h']
      · simp [h]
    · congr 1; funext z
      rcases z with _ | _ | _ <;> simp only [reach, via_call, Held.answer, across] <;> first | rfl | exact id_map _
  | away x =>
    have b : (Honest (G := At S W (alone W R₀ i)) i ∧ ∀ p ∈ d.map (descAt (alone W R₀ i)), (awayAt _ x).root ≠ some (.inl p)) ↔ ∀ p ∈ d, x.root ≠ some (.inl p) := by
      rw [root_at]
      rcases d with _ | p <;> rcases x.root with _ | _ | _ <;> simp [honest, desc_iff]
    rw [down, serve_map, serve_call]
    simp only [act, Keygen.answer, low, b]
    split_ifs
    · erw [← away_maps (c := W) (c' := alone W R₀ i)]
      simp only [via_map, Functor.map_map, root_at]
      congr 1; funext o
      rcases x.root with _ | _ | _ <;> cases o <;> simp
    · rfl
def grow : Act (Form pr S W D W) → Option (Description (At S W W)) → ℕ | .start, some _ => 1 | _, _ => 0
/-- What a request keeps at its party. -/
theorem act_keeps (d : Option (Description (At S W W))) (k : Key) (v : Seat (Form pr S W D W)) (x : Act (Form pr S W D W)) :
    Leaves (fun r => r.2.away = (noted d v x).away ∧ ((∀ y ∈ v.signers, y.2.i = i) → ∀ y ∈ r.2.signers, y.2.i = i) ∧
      r.2.runs.length = v.runs.length + grow x d) (act d k i x v) := by
  cases x with
  | start =>
    rcases d with _ | p
    · exact ⟨rfl, id, by simp [grow]⟩
    · exact leaves_map (leaves_all (fun _ => ⟨rfl, id, by simp [grow]⟩) _)
  | step m r =>
    simp only [act]; split
    · exact leaves_bind (leaves_all (fun _ => leaves_map (leaves_all (fun _ => ⟨rfl, id, by simp [grow]⟩) _)) _)
    · exact ⟨rfl, id, by simp [grow]⟩
  | recover r =>
    rcases d with _ | p
    · exact ⟨rfl, id, by simp [grow]⟩
    have : Yields (fun y => y.2.i = i) (recover (T := Form pr S W D W) p k i r) := by
      refine yields_any _ fun _ => yields_any _ fun _ => yields_bind (yields_mono (P := fun y => y.i = i) ?_ fun _ e => yields_pure e)
      unfold load
      exact yields_any _ fun _ => yields_any _ fun _ => yields_any _ fun _ => yields_any _ fun _ => yields_any _ fun _ => yields_any _ fun _ =>
        yields_any _ fun _ => yields_pure rfl
    refine leaves_bind (leaves_mono this fun o e => leaves_map (leaves_all (fun _ => ⟨rfl, fun h y hy => (List.mem_append.1 hy).elim (h y) fun hy => e y ?_,
      rfl⟩) _))
    simpa using hy
  | request n x =>
    rw [act]
    cases v.signers[n]? with
    | none => exact ⟨rfl, id, by simp [grow]⟩
    | some y => exact leaves_map (leaves_all (fun _ => ⟨rfl, id, by simp [grow]⟩) _)
  | away x =>
    rw [act, noted]
    split_ifs
    · exact leaves_map (leaves_all (fun _ => ⟨rfl, id, by simp [grow]⟩) _)
    · exact ⟨rfl, id, by simp [grow]⟩

/-! ## Each move -/
variable (z : Key)
def blank (l : List (Description (At S W W))) : Seat (Form pr S W D W) := ⟨[], [], fun _ => RimeEarned.start, l⟩
variable (R₀ i) in
def abs (s : State (Form pr S W D W)) : State (Form pr S W D W) × Keygen.State (Form pr S W D (alone W R₀ i)) :=
  ({ s with seed := update s.seed i z, seats := update s.seats i (blank (s.seats i).away), calls := update s.calls i [] },
    low R₀ i seed known s.description (s.seats i))
variable (R₀ i) in
def both (m : Move (Form pr S W D W)) (v : State (Form pr S W D W) × Keygen.State (Form pr S W D (alone W R₀ i))) :
    X (Form pr S W D (alone W R₀ i)) (m.Reply × State (Form pr S W D W) × Keygen.State (Form pr S W D (alone W R₀ i))) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (layer R₀ i m v.1).serve Keygen.answer v.2
variable (i) in
def Inv (s : State (Form pr S W D W)) : Prop := s.seed i = seed i ∧ known i = some (s.vk i) ∧ ∀ y ∈ (s.seats i).signers, y.2.i = i
variable (R₀ i) in
def Bad (s : State (Form pr S W D W)) : Prop := i ∈ s.fallen ∨ R₀ < (s.seats i).runs.length
theorem answer_keeps (m : Move (Form pr S W D W)) (s : State (Form pr S W D W)) : Leaves (fun r => s.fallen ⊆ r.2.fallen ∧ (r.2.seed = s.seed ∧ r.2.vk = s.vk) ∧
    ((∀ y ∈ (s.seats i).signers, y.2.i = i) → ∀ y ∈ (r.2.seats i).signers, y.2.i = i) ∧ (s.seats i).runs.length ≤ (r.2.seats i).runs.length) (answer m s) := by
  cases m with
  | ora => exact leaves_map (leaves_all (fun _ => ⟨Subset.refl _, ⟨rfl, rfl⟩, id, le_rfl⟩) _)
  | name p => rw [answer]; split_ifs; exacts [⟨subset_union_left, ⟨rfl, rfl⟩, id, le_rfl⟩, ⟨Subset.refl _, ⟨rfl, rfl⟩, id, le_rfl⟩]
  | corrupt l => exact ⟨subset_insert _ _, ⟨rfl, rfl⟩, id, le_rfl⟩
  | act l x =>
    refine leaves_map (leaves_mono (leaves_logged _ (act_keeps (i := l) s.description (s.seed l) (s.seats l) x) _) fun r k => ⟨Subset.refl _, ⟨rfl, rfl⟩, ?_⟩)
    by_cases e : i = l
    · subst e; simp only [update_self]; exact ⟨k.2.1, k.2.2 ▸ Nat.le_add_right _ _⟩
    · simp only [update_of_ne e]; exact ⟨id, le_rfl⟩
theorem same (m : Move (Form pr S W D W)) (s : State (Form pr S W D W)) (h : Inv i seed known s) (b : ¬ Bad R₀ i s) :
    (fun r => (r.1, abs R₀ i seed known z r.2)) <$> (answer m s).via (across _) = both R₀ i m (abs R₀ i seed known z s) ∨
      Leaves (fun r => Bad R₀ i r.2) ((answer m s).via (across (alone W R₀ i))) := by
  cases m with
  | ora y => left; rw [both, layer, routed]; exacts [by simp only [answer, via_map, Functor.map_map], nofun, nofun]
  | name p =>
    have ad : (abs R₀ i seed known z s).1.Admits p ↔ s.Admits p := and_congr_right' (and_congr_left' (forall_congr' fun l => by
      by_cases e : l = i
      · subst e; simp only [abs, update_self, blank]
      · simp only [abs, update_of_ne e]))
    by_cases a : s.Admits p
    swap; · left; simp only [both, layer, answer, ad, a, if_false, pure_bind, via_pure, serve_pure, map_pure]
    by_cases k : p.keys i = s.vk i
    swap; · exact .inr (.inl (by simp only [a, if_true]; exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, k⟩)))
    left
    have ok : (low R₀ i seed known s.description (s.seats i)).description = none ∧ descAt _ p ∉ (low R₀ i seed known s.description (s.seats i)).away ∧
        Injective (descAt (alone W R₀ i) p).keys ∧ ∀ l, Honest l → (low R₀ i seed known s.description (s.seats i)).vk l = some ((descAt _ p).keys l) :=
      ⟨by simp [low, a.1], by simpa [low, desc_iff] using a.2.1 i, a.2.2, fun l hl => by
        have e : l = i := by simpa [Honest] using hl
        rw [e]; exact h.2.1.trans (congrArg some k.symm)⟩
    simp only [both, layer, answer, ad, a, if_true, serve_seq, serve_call, via_pure, serve_pure, map_pure, Keygen.answer, pure_bind]
    erw [if_pos ok]; rfl
  | corrupt l =>
    by_cases e : l = i
    · exact .inr (.inl (e ▸ mem_insert_self _ _))
    · left; simp only [both, layer, answer, via_pure, serve_pure, map_pure, abs, update_of_ne e]
  | act l x =>
    rw [both, layer]
    by_cases e : l = i
    swap
    · left
      rw [if_neg e, routed]
      simp only [answer, via_map, Functor.map_map, abs, update_of_ne e, update_of_ne (Ne.symm e), update_comm e]
    subst e
    have kp := act_keeps (i := l) s.description (s.seed l) (s.seats l) x
    by_cases q : x = .start → s.description = none ∨ (s.seats l).runs.length < R₀
    swap
    · simp only [Classical.not_imp, not_or, not_lt] at q
      obtain ⟨rfl, q⟩ := q
      obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 q.1
      refine .inr (leaves_via (leaves_map (leaves_mono (leaves_logged _ kp _) fun r k => .inr ?_)))
      simp only [update_self, k.2.2, hp, grow]; omega
    left
    rw [if_pos rfl, serve_map, Functor.map_map]
    show _ = _ <$> (down R₀ l x).serve Keygen.answer (low R₀ l seed known s.description (s.seats l))
    rw [← act_down seed known _ _ h.2.2 x q, ← h.1, answer, via_map, Functor.map_map, Functor.map_map]
    conv_rhs => rw [← via_self (act ..), ← logged call _ (s.calls l), via_map, Functor.map_map]
    refine map_congr_leaves (leaves_via (leaves_mono (leaves_logged _ kp _) fun r k => ?_))
    simp only [abs, update_self, update_idem, k.1]
    cases x <;> first | rfl | (simp only [noted]; split_ifs <;> rfl)

/-! ## The whole run -/
def ending {G : Setting} {T : Signer G} (new : State T → Rime.Dig → Bytes → Bytes → Prop) (f : Keygen.Forgery G) (s : State T) : X T Bool :=
  s.description.elim (pure false) fun p => do
    (← (check p f.recoveryData).run).elim (pure false) fun g => verdict T (fun _ msg input => new s g.gid msg input) (fun y => call (Ora.f y)) g.pk
      (fun i => (s.seats i).records g.gid) f.ctx f.msg f.sig
theorem mem_clear {G : Setting} {T : Signer G} {s : State T} {c g msg y} {i : Party G} :
    i ∈ s.clear R₀ c g msg y ↔ i ∉ s.fallen ∧ (s.seats i).runs.length ≤ R₀ ∧ c ((s.seats i).records g) msg y := by simp only [State.clear, mem_filter, mem_univ, true_and]
theorem via_pointOf {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} (g : (x : Q) → Prog Q' R' (R x)) (h : Bytes → Prog Q R Out) (k msg sg) :
    (pointOf h k msg sg).via g = pointOf (fun y => (h y).via g) k msg sg := by
  unfold pointOf
  cases Shared.Games.Strong.sigDecode sg <;> simp only [Option.elim, via_bind, via_pure, via_verify', via_recompute', via_ite]
theorem verdict_true {G : Setting} {T : Signer G} {Q : Type} {R : Q → Type} (c : Keygen.Win T) (h : Bytes → Prog Q R Out) (k l ctx M sg) :
    (· = true) <$> verdict T c h k l ctx M sg = pointOf h k (format ctx M) sg >>= fun a => pure (ctx.length < 256 ∧ ∃ x ∈ a, c l (format ctx M) x) := by
  simp only [verdict, _root_.map_bind, map_pure, decide_eq_true_eq]
theorem run_le (cp : ℕ) (w : RimeCapped.Win) (p : Prog (Move (Form pr S W D W)) Move.Reply (Keygen.Forgery (At S W W))) {s : State (Form pr S W D W)}
    (h : Inv i seed known s) : ((p.serve answer s >>= fun r => (· = true) <$> ending (fun s g msg y => i ∈ s.clear R₀ (won cp w) g msg y) r.1 r.2).via (across _)).Below
      (((fun r => (⟨dataAt _ r.1.recoveryData, r.1.ctx, r.1.msg, r.1.sig⟩ : Keygen.Forgery _)) <$> p.serve (layer R₀ i) (abs R₀ i seed known z s).1).serve Keygen.answer
        (abs R₀ i seed known z s).2 >>= fun r => (· = true) <$> Hops.ending _ (wonAt pr S _ D cp w i) r.1 r.2) := by
  rw [serve_map, serve_serve_pair, via_bind, via_serve, bind_map_left, bind_map_left]
  refine serve_until (h' := both R₀ i) (abs R₀ i seed known z) (Inv := Inv i seed known) (Bad := Bad R₀ i)
    (fun m s h => leaves_via (leaves_mono (answer_keeps (i := i) m s) fun r k => ⟨k.2.1.1 ▸ h.1, k.2.1.2 ▸ h.2.1, k.2.2.1 h.2.2⟩))
    (fun m s _ b => leaves_via (leaves_mono (answer_keeps (i := i) m s) fun r k => b.imp (k.1 ·) (·.trans_le k.2.2.2))) (same seed known z)
    (fun o s b => leaves_via ?_) (fun o s => ?_) p h
  · rw [ending]
    cases s.description with
    | none => exact nofun
    | some p =>
      rw [Option.elim_some, _root_.map_bind]
      refine leaves_bind (leaves_all (fun g => ?_) _)
      cases g with
      | none => exact nofun
      | some g =>
        rw [Option.elim_some, verdict_true]
        refine leaves_bind (leaves_all (fun a ⟨_, x, _, c⟩ => ?_) _)
        exact b.elim (mem_clear.1 c).1 (mem_clear.1 c).2.1.not_gt
  · simp only [ending, Hops.ending, abs, low]
    cases s.description with
    | none => exact .refl _
    | some p =>
      simp only [Option.map_some, Option.elim_some]
      erw [← check_maps (c := W) (c' := alone W R₀ i)]
      simp only [via_bind, _root_.map_bind]
      rw [via_map, bind_map_left]
      refine .right _ fun g => ?_
      cases g with
      | none => exact .refl _
      | some g =>
        simp only [Option.map_some, Option.elim_some, verdict_true, via_bind, via_pointOf, via_pure, via_call]
        have : (fun y => across (alone W R₀ i) (Ora.f (T := Form pr S W D W) y)) = fun y => call (Ora.f y) := funext fun _ => id_map _
        rw [this]
        refine .right _ fun a => .pure fun ⟨l, x, hx, c⟩ => ?_
        exact ⟨l, x, hx, by simpa only [wonAt, Keygen.under, if_true, groupAt, won] using (mem_clear.1 c).2.2⟩
end EarnedProperties.Seeds
