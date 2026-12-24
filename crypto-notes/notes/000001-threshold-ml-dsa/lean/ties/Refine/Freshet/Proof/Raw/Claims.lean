import Refine.Freshet.Proof.Raw.Top
import Refine.Freshet.Proof.Raw.Mean
import Refine.Nilas.Proof.PublicKey
/-! # The bounds on bytes, and what the game on bytes plays -/
noncomputable section
namespace Refine.Freshet.Whole.Raw
open Aeneas Aeneas.Std Common Rust freshet Spec Prepare Classical Function MeasureTheory
open Refine.Nilas (label padOfStream first)
open Refine.Nilas.Code (value)
open Refine.RangeKeys (candidate)
open Refine.RangeKeys.Spec (Vals zeros seedBytes)
open _root_.Freshet
open _root_.Freshet.Dealing (Point)
open scoped ENNReal
open Finset Oracle
/-- The bound of Secure, with a real term that is not negative. -/
theorem secure_pos [Lock] (Y : Setting) E (A : Adversary Y) (m q n u : ℕ) (ok : Y.Ok) (hc : Counted A m q n u)
    (W : ShortLived.Widths) (eS μ e δ : ℝ) (hfit : Y.G.views.S.Fit W eS μ) (he : 0 ≤ e) (near : Core.Late.RawNear W e δ) (hδ : 0 ≤ δ) :
    let qh := hashes Y q n; let qm := moves Y n; let B := plain A
    let x := loss E B q n + guessed Y n u + Dealing.lossDeal Y.G (qh + qm * Y.G.perMove) +
      ∑ j ∈ Finset.range (Y.K * m), Dealing.perKeyLate W eS e δ (Y.G.coreCalls 0 qh qm) (Views.toNth j (Dealing.toViews (toModel E B))) +
      Views.lockLoss Y.G.views (qh + (2 * Y.s.n + 2 * Y.K + 10) * qm)
    0 ≤ x ∧ chance A Won ≤ chance A (·.2.1) + .ofReal x := by
  obtain ⟨win, hc', hm⟩ := carried Y E A m q n u ok hc
  obtain ⟨v, -, zero, calls, -⟩ := Whole.carried Y E (plain A) q n u ok hc'
  have b := Dealing.unforgeableOpened Y.G 0 v ⟨trivial, fun _ _ => trivial⟩ W eS μ e δ hfit he near hδ (toModel E (plain A)) m _ _
    (Opened.toModel_names E hm) (fun i => (calls i).1) fun i => (calls i).2
  rw [Dealing.boundOpened, zero, zero_add] at b
  have p0 : 0 ≤ Dealing.chance (toModel E (plain A)) Dealing.Ending.Forged := ENNReal.toReal_nonneg
  have p1 : 0 ≤ loss E (plain A) q n := add_nonneg (sum_nonneg fun _ _ => ENNReal.toReal_nonneg) (by positivity)
  have p2 : 0 ≤ guessed Y n u := by unfold guessed; positivity
  refine ⟨by linarith, win.trans ?_⟩
  rw [add_comm]
  exact add_le_add le_rfl (ENNReal.ofReal_le_ofReal (by linarith))
theorem secure : Secure := by
  intro _ Y E A m q n u ok hc W eS μ e δ hfit he near hδ
  exact (secure_pos Y E A m q n u ok hc W eS μ e δ hfit he near hδ).2
theorem secureAtRows : SecureAtRows := by
  intro _ Y E A m q n u ok hc hq hn U1 hU w mem hw εM εS hM0 hB
  obtain ⟨hL, fit, -, hb, f1, f2⟩ := Sound.at_row ok U1 mem hw
  obtain ⟨core, once⟩ := once_names ok hq hn U1 hU
  refine (secure Y E A m q n u ok hc w.widths _ _ _ _ fit Rows.rowsRawNear_core.2.1 (Rows.rowsRawNear_core.1 w mem) (by positivity)).trans
    (add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_))
  have keys : ∑ j ∈ range (Y.K * m), Dealing.perKeyLate w.widths (1 / 2 ^ 77) Rows.rawE (1 / 2 ^ 200) (Y.G.coreCalls 0 (hashes Y q n) (moves Y n))
      (Views.toNth j (Dealing.toViews (toModel E (plain A)))) ≤ m * Y.K * (1.004 * εM + 1.005 * (Y.row.L + 1) * εS + 1.001 / 2 ^ 160) :=
    (sum_le_sum fun j hj => Rows.late_terms hL f1 f2 hb _ core hM0 (hB j (mem_range.1 hj)).1 (hB j (mem_range.1 hj)).2).trans_eq (by
      rw [sum_const, card_range, nsmul_eq_mul, show Y.G.views.S.cap = Y.row.L from rfl]; push_cast; ring)
  unfold loss
  linarith
theorem same : Same := fun _ _ _ A _ ok hE => by
  rw [game_odds, game_odds]; exact le_antisymm (odds_twin ok (match_bytes ok).1 A hE) (odds_twin ok (match_bytes ok).2 A hE)
variable [Lock] {Y : Setting}

/-! ## Calls that answer, and the crate's readings -/
theorem hash_answers {π t r a k} {e : Stage Y} {y} (z : Point Y.G) (h : place e.2.1 z = some y) :
    host π t r a k (.hash y) e = pure (some (r y), e) := by rw [host, if_pos ⟨⟨z, (place_split h).1⟩, h⟩]
theorem form_at (κ : Fin Y.U) (pd : Dig) (tb : Bytes) :
    form κ [] [] pd (.g (.table (.ofFn pd ++ tb) (Y.G.ents κ (entriesIn Y tb)))) = some ("freshet/table", le 1 Y.s.n ++ tb) := by
  simp only [form, List.take_left' List.length_ofFn, List.drop_left' List.length_ofFn]
  exact if_pos ⟨trivial, rfl⟩
theorem table_place {S : Seats Y} {κ pd z x} (h : form κ [] [] pd z = some ("freshet/table", x.1)) (e : S (.inr z) = some (.inr x)) :
    place S z = some (label "freshet/table", x.1) := by
  rw [place_eq, (form_table h).1, Option.elim, spot_table h x.2]
  exact Option.filter_eq_some_iff.2 ⟨rfl, decide_eq_true fun _ => ⟨x, e, rfl⟩⟩
theorem table_short (ok : Y.Ok) {κ g} {x : Prepare.Opened} {O req keys} (hg : g.s = Y.s) (hx : x.Ok g) (sh : x.session.shape = shapeOf (Y.sh κ)) (d : x.digest.length = 64)
    (e : x.plan.keys O g x.session.sid x.sorted x.digests req = .ok keys) {n} (l : req.length = n + 774 * x.session.shape.views) :
    (le 1 Y.s.n ++ (x.digest ++ (x.session.shape.terms keys).bytes ++ Nilas.byteList x.base ++ req.drop n)).length ≤ 2 ^ 24 := by
  obtain ⟨hK, hs, -⟩ := Sound.sizes ok κ
  have hL : Y.row.L ≤ 1024 := hs.trans (by unfold Setting.span; split_ifs <;> omega)
  have z := Oracle.sizes ok hg κ
  have v : x.session.shape.views ≤ 16 * 1024 := by rw [sh, z.views]; exact Nat.mul_le_mul hK hL
  have kl : keys.length ≤ 1952 * 16 := by
    unfold Plan.keys at e
    dsimp only at e
    split at e <;> cases e
    rw [List.length_flatMap, List.map_congr_left (g := fun _ => 1952) fun _ _ => Refine.Nilas.encode_length _, List.map_const', List.sum_replicate, List.length_range, hx.2.2.1.2.2.2.2.2, sh, z.keys]
    rw [smul_eq_mul]; omega
  have := hx.1.2.2.2.1; have := hx.2.2.2.2.2.2.2.1; have := ok.size.2
  have : g.s.t ≤ 128 := by rw [hg]; unfold Spec.Setting.t; omega
  simp only [List.length_append, le_length, terms_length, Shape.terms, Nilas.byteList, List.length_map, List.length_drop]
  omega
omit [Lock] in
theorem answers : Answers := by
  intro _ Y π t r a k e κ S H
  have view {s x} (z) (h : form κ [] [] 0 z = some (s, x)) (n : num z = none := by rfl) (hs : s ∈ viewLabels := by decide) : H (label s, x) :=
    hash_answers z (view_place (spot_of h ((by decide : ∀ s ∈ viewLabels, s ∉ _) s hs)) n (view_table (List.mem_append_right _ hs)))
  refine ⟨fun x => view (.g (.digest x)) rfl, fun d => ⟨view (.g (.mult d)) rfl, fun φ => view (.g (.salt d φ)) rfl, fun l hl i y => ?_⟩, fun n hn i b o => ⟨?_, fun c => ?_⟩,
    fun pd z x h c => hash_answers z (table_place h c), fun i n c d => by rw [host, Seats.take, if_pos ⟨c, d⟩],
    fun ok g x O req keys pd hg hx sh d c n l => ⟨table_short ok hg hx sh d c l, _, form_at ..⟩⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl
    exacts [view (.g (.check d i y)) rfl, view (.g (.key d i y)) rfl, view (.g (.pad d i y)) rfl]
  · exact hash_answers (.draw (κ, i, b) o) (by
      rw [place_eq, num, Option.elim, show e.2.1.name κ = _ from hn, Option.bind_some]; exact spot_of (κ := κ) (own := []) (pd := 0) (if_pos rfl) (by decide))
  · exact hash_answers (.commit (κ, i, b) o) (by
      rw [place_eq, num, Option.elim, show e.2.1.name κ = _ from hn, Option.bind_some]; exact spot_of (κ := κ) (own := []) (pd := 0) (if_pos ⟨rfl, c⟩) (by decide))
theorem got_congr {z : Point Y.G} (h : Simple z) (v : z.Ans) {F G : Flow} (a : ∀ p < hd z, F p = G p) (b : ∀ k < cnt z, kept F (hd z) k = kept G (hd z) k) :
    got z v F = got z v G := by
  rcases z with _ | z | _ | ⟨e, σ⟩ | _ | _ | _ | _ | _ | _ | _ <;> try exact h.elim
  · cases z <;> try exact h.elim
    case mult d => exact funext fun k => congrArg (ofVals · _) (List.map_congr_left fun j hj => b j (List.mem_range.1 hj))
    case pad d i y => exact funext fun j => b j (j.2.trans_eq width_eq)
    all_goals exact funext fun i => a i i.2
  · rw [hd_draw] at a b
    rw [got_draw, got_draw]
    exact Prod.ext (funext fun i => if_ctx_congr Iff.rfl (a i) fun _ => rfl) (funext fun j => b j j.2)
omit [Lock] in
theorem real : Real := ⟨fun _ h => { h with g := rfl, gq := fun _ _ => rfl }, fun Y n z v f F ok y hy fit e => by
  have same {p} (hp : p < 2 ^ 18) : flow f p = F p := (flow_lt _ hp).trans (e _)
  rcases spot_reads ok List.length_ofFn hy with ⟨⟨_, _, rfl⟩, -⟩ | ⟨c, -⟩
  · rw [got_commit, got_commit, digest_eq, digest_eq, Nilas.Raw.pad_congr fun p _ hp => same (by omega)]
    exact congrArg (·, _) (funext fun i => same (by omega))
  · have := (sizes z).1
    exact got_congr c v (fun p hp => same (by omega)) fun k hk => kept_congr (fun p hp => same (by omega)) (hk.trans_le (room ok List.length_ofFn hy c fit))⟩

/-! ## Each run on a table is a run on bytes -/
theorem zero_fits (y : Spot) : Fits Y y 0 := by
  have z : flow 0 = 0 := funext fun i => by unfold flow; split <;> rfl
  unfold Fits; split
  · rw [z]; exact full_zero
  · exact fun h _ => le_trans (by norm_num) (Nat.count_iff_forall.2 fun i _ => by simp [z, candidate, q]).ge
theorem place_inj (ok : Y.Ok) {S : Seats Y} (hS : ∀ i j n, S i = some n → S j = some n → i = j) {z z' y} (h : place S z = some y) (h' : place S z' = some y) : z = z' := by
  obtain ⟨c, -, ⟨i, n, e1, e2, e, e3⟩ | ⟨e1, e2, s, hs, e⟩⟩ := place_split h <;> obtain ⟨c', -, ⟨j, n', d1, d2, d, d3⟩ | ⟨d1, d2, s', hs', d⟩⟩ := place_split h'
  · obtain ⟨rfl, f⟩ := key_inj e3 d3 (e.trans d.symm)
    exact slot_inj ok c c' e1 (hS _ _ _ d2 e2 ▸ d1) f
  · exact absurd (e ▸ d) (at_view hs')
  · exact absurd (d ▸ e) (at_view hs)
  · exact view_inj ok e1 d1 e2 d2
theorem bytes_for (ok : Y.Ok) {S : Seats Y} (hS : ∀ i j n, S i = some n → S j = some n → i = j) (T : Y.Table) : ∃ t r, (∀ y, Fits Y y (r y)) ∧ read t r S = T := by
  refine ⟨fun z => if (place S z).isSome then got z (T z) (flow 0) else T z,
    fun y => if h : ∃ z, place S z = some y then fun p => mend h.choose (T h.choose) (flow 0) p else 0, fun y => ?_, funext fun z => ?_⟩
  · dsimp only; split
    · next h => obtain ⟨_, l, e⟩ := (place_split h.choose_spec).2.1; exact (swap_back ok l e _ (zero_fits y)).1
    · exact zero_fits y
  · rw [read]
    cases e : place S z with
    | none => rfl
    | some y =>
      have h : ∃ z, place S z = some y := ⟨z, e⟩
      obtain ⟨_, l, d⟩ := (place_split e).2.1
      rw [Option.elim, dif_pos h, place_inj ok hS h.choose_spec e]
      exact (swap_back ok l d _ (zero_fits y)).2.1
abbrev list (xs : List (Move Y)) : Prog (Move Y) Move.Reply Unit := xs.foldr (fun x p => .ask x fun _ => p) (.ret ())
section
open Aeneas.Std.WP Refine.Freshet.Whole.Frame
/-- Names have 64 bytes. -/
theorem names_move {T : Y.Table} {a k} (ok : Y.Ok) (x : Whole.Move Y) {s : State Y} (w : Well a s) (h : ∀ κ, ∀ y ∈ s.hall.names κ, y.length = 64) :
    ∀ e ∈ (Common.fixed (fun _ => ()) (Whole.host T a k x s)).support, Well a e.2 ∧ ∀ κ, ∀ y ∈ e.2.hall.names κ, y.length = 64 := by
  by_cases hx : ∀ κ l c, x ≠ .ask κ l c
  · refine fun e he => ⟨host_well ok x hx w e he, fun κ => ?_⟩
    rw [(serve_names (π := id) x e (by cases x <;> exact he) κ).2 fun l c e => absurd e (hx κ l c)]; exact h κ
  obtain ⟨κ, l, c, rfl⟩ : ∃ κ l c, x = .ask κ l c := by simpa using hx
  have done {v : (Whole.Move.ask κ l c).Reply × State Y} (hv : Well a v.2 ∧ v.2.hall = s.hall) :
      ∀ e ∈ (Common.fixed (fun _ => ()) (pure v : Play _)).support, Well a e.2 ∧ ∀ κ, ∀ y ∈ e.2.hall.names κ, y.length = 64 :=
    fun e he => by rw [Fix.pure, PMF.mem_support_pure_iff] at he; rw [he, hv.2]; exact ⟨hv.1, h⟩
  rw [Whole.host]; split
  swap; · exact done ⟨w, rfl⟩
  next grp hg =>
  split
  · exact done ⟨w, rfl⟩
  next hc =>
  intro e he
  rw [Fix.bind, PMF.mem_support_bind_iff] at he
  obtain ⟨R, -, he⟩ := he
  obtain ⟨h1, h2, -⟩ := w.2 grp hg
  obtain ⟨⟨p', r⟩, e1, e2, e3⟩ := spec_imp_exists (Run.run_spec (X := Y.X _) ⟨ok.wide, runs_for ok _ T a s κ l R (s.hall.enter Proc.read .idle .gone κ l c).read c, h1, h2⟩ (Y.sh κ)
    ⟨.ofNat _ (l.val + 1)⟩ (arr 64#usize R.seed) (Y.lasting l) (well_enter w hg).1 (not_not.1 (not_or.1 hc).2))
  dsimp only at he
  rw [Run.value_ok e1, Option.elim_some, Whole.Frame.closes_eq] at he
  split at he
  · exact done ⟨w, rfl⟩ e he
  next ad =>
  rw [Fix.map, PMF.mem_support_map_iff] at he
  obtain ⟨_, -, rfl⟩ := he
  refine ⟨well_closed w hg rfl e2 e3 (not_not.1 ad), ?_⟩
  dsimp only
  rw [closed_same.2.1]
  cases c <;> try exact h
  simp only [Hall.leave]
  split
  swap; · exact h
  split
  swap; · exact h
  next y hy =>
  intro κ' x hx
  by_cases d : κ' = κ
  swap; · exact h κ' x ((update_of_ne d ..).symm.trans hx)
  subst d
  obtain rfl : y.session.sid = x := Option.some.inj ((update_self κ' _ s.hall.names).symm.trans hx)
  have e3 := congrArg Prod.fst e3
  have dead := (well_enter (κ := κ') (l := l) w hg).2 (id : ¬ Later (.join ‹_› ‹_›))
  generalize (s.hall.enter ..).read = z at e3 dead
  rw [show (p', r).1.read = _ from hy] at e3
  cases z <;> first | exact (dead trivial).elim | cases e3 | skip
  simp only [step, next] at e3
  split at e3 <;> cases e3
  next v hv => unfold Greeted.join at hv; split_ifs at hv; cases hv; exact List.length_ofFn
end
theorem code_all (ok : Y.Ok) {t r a k} {S : Seats Y} (hS : ∀ κ, S.name κ ≠ none) (xs : List (Whole.Move Y)) : ∀ (s s' : State Y) (f : Prop), Well a s →
    (∀ κ, ∀ y ∈ s.hall.names κ, y.length = 64) → ((), s') ∈ (Common.fixed (fun _ => ()) ((sends xs).serve (Whole.host (read t r S) a k) s)).support →
    ∃ c, Runs id t r a k (xs.map .code) (s, S, f) (s', S, c) ∧ (∀ κ, ∀ y ∈ s'.hall.names κ, y.length = 64) ∧
      ((∀ s x, Well a s → Claimed (read t r S) a s S x) → f → c) := by
  induction xs with
  | nil => exact fun s s' f _ l h => by cases (PMF.mem_support_pure_iff ..).1 h; exact ⟨f, (PMF.mem_support_pure_iff ..).2 rfl, l, fun _ => id⟩
  | cons x xs ih =>
    intro s s' f w l h
    change _ ∈ (Common.fixed _ (Prog.bind _ _)).support at h
    rw [Refine.Nilas.Code.fixed_bind, PMF.mem_support_bind_iff] at h
    obtain ⟨e, h1, h2⟩ := h
    obtain ⟨w', l'⟩ := names_move ok x w l e h1
    have go {u c} (hu : u ∈ (Common.fixed (fun _ => ()) (host id t r a k (.code x) (s, S, f))).support) (h : Runs id t r a k (xs.map .code) u.2 (s', S, c)) :
        Runs id t r a k ((x :: xs).map .code) (s, S, f) (s', S, c) := by
      change _ ∈ (Common.fixed _ (Prog.bind _ _)).support
      rw [Refine.Nilas.Code.fixed_bind, PMF.mem_support_bind_iff]; exact ⟨u, hu, h⟩
    rw [host] at go
    cases c : shut S x <;> rw [c] at go
    · obtain ⟨c, r1, r2, r3⟩ := ih _ _ (f ∧ Claimed (read t r S) a s S x) w' l' h2
      refine ⟨c, go (u := (e.1, e.2, S, _)) ?_ r1, r2, fun d hf => r3 d ⟨hf, d s x w⟩⟩
      rw [Option.elim_none, Fix.map]
      exact (PMF.mem_support_map_iff ..).2 ⟨e, by cases x <;> exact h1, rfl⟩
    · obtain rfl : e.2 = s := by
        cases x <;> try cases c
        · rw [(PMF.mem_support_pure_iff ..).1 h1]
        · rw [shut, if_neg fun d => hS _ d.1] at c; cases c
      obtain ⟨c, r1, r2⟩ := ih _ _ f w' l' h2
      exact ⟨c, go ((PMF.mem_support_pure_iff ..).2 rfl) r1, r2⟩
theorem well_start {a} : Well a (.start : State Y) := ⟨fun _ => ⟨rfl, fun _ _ => rfl⟩, fun _ h => by cases h⟩
theorem on_bytes (ok : Y.Ok) {t r a k xs} {S₀ S : Seats Y} {s c} (one : Runs id t r a k xs (.start, S₀, True) (s, S, c)) (hs : Seated (s, S, c)) :
    ∃ H, H.names = s.hall.names ∧ Runs (onto Y r) t r a k xs (.start, S₀, True) ({ s with hall := H }, S, True) := by
  have d := twin_run (a := a) (k := k) (B := fun _ => r) ok (match_bytes (t := t) (b := r) ok).2 (list xs) ⟨rfl, rfl⟩ well_start well_start (S := S₀) (fun _ _ => rfl) (id : True → True)
    (fun u => ind (u = ((), s, S, c))) (fun v => ind (Twin s v.2.1 ∧ v.2.2.1 = S ∧ v.2.2.2)) (fun _ => ind_le_one _) fun u v e => ind_mono fun d => by
      subst d
      exact e.elim (fun e => absurd hs (not_seated e)) fun ⟨_, e1, e2, e3⟩ => ⟨e1, e2.symm, e3 hs.2⟩
  by_contra no
  rw [← host_drive, ← host_drive, (mean_ind_eq_zero _ fun v : Unit × Stage Y => Twin s v.2.1 ∧ v.2.2.1 = S ∧ v.2.2.2).2 fun ⟨_, s', S', c'⟩ hv ⟨e1, (e2 : S' = _), (e3 : c')⟩ =>
    no ⟨s'.hall, congrArg (·.names) e1.2, by rw [← show s' = _ from e1.1]; rw [e2, eq_true e3] at hv; exact hv⟩,
    mul_zero, add_zero, nonpos_iff_eq_zero, mean_ind_eq_zero] at d
  exact d _ one rfl
omit [Lock] in
theorem greets : Greets := fun Y π t r a k T κ l s S c => by
  have e : serve π (read t r S) a k (.ask κ l .hello) s = serve π T a k (.ask κ l .hello) s := rfl
  rw [host, shut, if_neg fun d => d.2 rfl, Option.elim_none, e]
  simp only [Claimed, and_true]
omit [Lock] in
theorem plays : Plays := fun Y S T ok inj hS => by
  obtain ⟨t, r, fit, rfl⟩ := bytes_for ok inj T
  refine ⟨t, r, fit, rfl, fun a k xs s h => ?_⟩
  obtain ⟨c, one, -⟩ := code_all ok hS xs _ _ True well_start (fun _ _ h => by cases h) h
  exact ⟨c, one, on_bytes ok one⟩

/-! ## A random function at all other inputs -/
theorem ok_on (ok : Y.Ok) (G) : (Setting.on Y G).Ok :=
  have L := ok.lengths
  { ok with lengths := ⟨L.kemKey, L.encaps, L.decaps, L.keys, L.once, L.made, L.full, L.taken⟩ }
omit [Lock] in
theorem random : Random := by
  intro _ Y E A m q n u _ μ _ ok hc hq hn U1 hU w mem hw εI εM εS hM0 hB hI
  have via (G) {o o' k i} (h : ∀ x, (opens G x).Calls o (o' x).toNat) (c : (A i).Calls o' k) : (sees G A i).Calls o k :=
    (Prog.Calls.via (k := 1) (fun x => (h x).mono (Nat.one_mul _).ge) c).mono (Nat.one_mul k).le
  have cnt (G) : Counted (sees G A) m q n u := fun i => by
    refine ⟨via G (fun x => ?_) (hc i).1, via G (fun x => ?_) (hc i).2.1, via G (fun x => ?_) (hc i).2.2.1, .via_same (fun x => ?_) (hc i).2.2.2⟩
    iterate 3
      rcases x with (x | _ | _) | y
      · cases x <;> exact ⟨le_rfl, fun _ => trivial⟩
      · exact ⟨le_rfl, fun _ => trivial⟩
      · exact ⟨le_rfl, fun _ => trivial⟩
      · simp only [opens, Sum.elim_inr]; cases names y; exacts [trivial, ⟨le_rfl, fun _ => trivial⟩]
    have z {b : Bool} (h : b = false) : b.toNat ≤ 0 := by rw [h]; rfl
    rcases x with (x | _ | _) | y
    · cases x
      case ask κ l c => exact ⟨z (decide_eq_false fun d => d (by cases c <;> exact Subset.rfl)), fun _ => trivial⟩
      all_goals exact ⟨z (stray_none rfl), fun _ => trivial⟩
    · exact ⟨z (stray_none rfl), fun _ => trivial⟩
    · exact ⟨z (stray_none rfl), fun _ => trivial⟩
    · rw [opens]; cases names y; exacts [trivial, ⟨z (stray_none rfl), fun _ => trivial⟩]
  obtain ⟨hL, fit, -, hb, f1, f2⟩ := Sound.at_row ok U1 mem hw
  obtain ⟨core, -⟩ := once_names ok hq hn U1 hU
  let B G := plain (sees G A)
  let ids G := ∑ i : Party Y, Y.scheme.euf World.rom.env (toForger (Y := Setting.on Y G) E (B G) i)
  let keys G := ∑ j ∈ range (Y.K * m), Dealing.perKeyLate (G := (Setting.on Y G).G) w.widths (1 / 2 ^ 77) Rows.rawE (1 / 2 ^ 200)
    (Y.G.coreCalls 0 (hashes Y q n) (moves Y n)) (Views.toNth j (Dealing.toViews (toModel (Y := Setting.on Y G) E (B G))))
  have each (G) : 0 ≤ ids G + keys G + 1.1 * (q + u + 2 ^ 44 * (n + 1)) / 2 ^ 205 ∧
      chance (sees G A) Won ≤ chance (sees G A) (·.2.1) + .ofReal (ids G + keys G + 1.1 * (q + u + 2 ^ 44 * (n + 1)) / 2 ^ 205) := by
    obtain ⟨p, b⟩ := secure_pos (Setting.on Y G) E (sees G A) m q n u (ok_on ok G) (cnt G) w.widths _ _ _ _ fit Rows.rowsRawNear_core.2.1
      (Rows.rowsRawNear_core.1 w mem) (by positivity)
    obtain ⟨-, once⟩ := once_names (ok_on ok G) hq hn U1 hU
    refine (fun le => ⟨p.trans le, b.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal le))⟩) ?_
    unfold loss
    linarith [show ids G = ∑ i, (Setting.on Y G).scheme.euf World.rom.env (toForger (Y := Setting.on Y G) E (plain (sees G A)) i) from rfl,
      show keys G = ∑ j ∈ range ((Setting.on Y G).K * m), Dealing.perKeyLate w.widths (1 / 2 ^ 77) Rows.rawE (1 / 2 ^ 200)
        ((Setting.on Y G).G.coreCalls 0 (hashes (Setting.on Y G) q n) (moves (Setting.on Y G) n))
        (Views.toNth j (Dealing.toViews (toModel (Y := Setting.on Y G) E (plain (sees G A))))) from rfl]
  refine Mean.lintegral_le (((Mean.sum univ fun i _ => hI i).add (Mean.sum (range (Y.K * m)) fun j hj =>
    late_mean (S := Y.G.views.S) hL f1 f2 hb _ core hM0 (hB j (mem_range.1 hj)).1 (hB j (mem_range.1 hj)).2)).add (.const _) |>.mono (fun _ => le_rfl) (le_of_eq ?_))
    (fun G => (each G).1) fun G => (each G).2
  rw [card_univ, Fintype.card_fin, card_range, show Y.G.views.S.cap = Y.row.L from rfl]; push_cast; ring
omit [Lock] in
theorem noted : Noted := by
  intro _ Y g T a κ l R x req y r v t N hs hN secret Counts l64 l32
  have listed : ∀ m ∉ Y.C, ∀ k ∈ [pair t.sid (l + 1) (m + 1) ++ secret m, link Y.O t.sid (l + 1) (m + 1) (secret m),
      sieve Y.O t.sid (l + 1) (m + 1) (secret m)], k ∈ newSecrets l (N κ l) := fun m hm k hk => by
    rw [hN]
    exact List.mem_flatMap.2 ⟨m, List.mem_filter.2 ⟨List.mem_finRange m, by simpa using hm⟩, hk⟩
  have of {z k} (e : names z = some k) (h : k ∈ newSecrets l (N κ l) ∨ Hidden N ⊥ k) : Counts z := ⟨k, e, h, fun G => by rw [opens, e]; rfl⟩
  have keyed {s : String} {k : Bytes} (hs : s ∈ ["freshet/stream", "freshet/link", "freshet/sieve", "freshet/grain", "freshet/leaf", "freshet/column", "freshet/echo",
      "freshet/stamp"]) (lk : k.length = 98) (w) : names (label s, k ++ w) = some k := by
    rw [names, if_neg ((by decide : ∀ s ∈ _, label s ≠ label "freshet/dealer") s hs), if_pos (List.mem_map_of_mem hs), List.take_left' lk]
  have lp (m : Party Y) {u : Bytes} (h : u.length = 32) : (pair t.sid (l + 1) (m + 1) ++ u).length = 98 := by simp [pair, l64, h]
  have plain (m) (hm : m ∉ Y.C) {s : String} (hs : s ∈ ["freshet/stream", "freshet/link", "freshet/sieve", "freshet/grain", "freshet/leaf", "freshet/column",
      "freshet/echo", "freshet/stamp"]) : Counts (label s, pair t.sid (l + 1) (m + 1) ++ secret m) :=
    of (by have := keyed hs (lp m (l32 m)) []; rwa [List.append_nil] at this) (.inl (listed m hm _ List.mem_cons_self))
  refine ⟨fun s z h => ?_, fun m hm => ⟨fun s h => plain m hm (by revert s; decide), fun s h w =>
    of (keyed (s := s) (k := link Y.O t.sid (l + 1) (m + 1) (secret m)) (by revert s; decide) (lp m List.length_ofFn) w) (.inl (listed m hm _ (List.mem_cons_of_mem _ List.mem_cons_self)))⟩⟩
  obtain ⟨v, h⟩ := Option.isSome_iff_exists.1 h
  have h' := h
  rcases dealer_cases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨_, rfl, -⟩ | ⟨_, rfl, -⟩ | ⟨m, rfl, rfl, -⟩ | ⟨m, hm, c⟩
  · obtain ⟨k, hk, c⟩ := Oracle.any_some h'
    have pre : List.ofFn R.seed <+: z := by
      simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_flatMap, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | ⟨b, -, rfl | rfl⟩ | ⟨m, -, rfl | hk⟩
      · exact (Oracle.on_some.1 c).2.1
      iterate 4 exact absurd (Oracle.on_some.1 c).1 (by decide)
      split at hk
      · cases hk
      · exact absurd (only_leaves _ _ _ _ _ (by rw [← List.mem_singleton.1 hk, c]; rfl)) (by decide)
    obtain ⟨w, rfl⟩ := pre
    exact .inr (.inr (of (by rw [names, if_pos rfl, List.take_left' List.length_ofFn]) (.inr ⟨κ, l, .inl ⟨R.seed, by rw [hN]; rfl, rfl⟩⟩)))
  iterate 3 exact .inl (by decide)
  · rw [← hs]
    by_cases hm : m ∈ Y.C
    exacts [.inr (.inl ⟨m, hm, rfl, rfl⟩), .inr (.inr (plain m hm (by decide)))]
  · rw [← hs] at c
    obtain ⟨k, hk, c⟩ := Oracle.any_some c
    obtain ⟨b, -, hk⟩ := List.mem_flatMap.1 hk
    rcases List.mem_pair.1 hk with rfl | rfl
    · obtain ⟨rfl, rfl, -⟩ := Oracle.on_some.1 c
      exact .inr (.inr (of (keyed (s := "freshet/grain") (k := sieve Y.O t.sid (l + 1) (m + 1) (secret m)) (by decide) (lp m List.length_ofFn) _) (.inl (listed m hm _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
    · obtain ⟨rfl, ⟨w, rfl⟩, -⟩ := Oracle.on_some.1 c
      exact .inr (.inr (of (keyed (s := "freshet/leaf") (by decide) (lp m List.length_ofFn) w) (.inr ⟨κ, l, .inr ⟨m, hm,
        ⟨t.sid, r[0]!, r[m.val + 2]!, secret m, R.grain m, R.leaf m⟩, by rw [hN]; rfl, b, id, rfl⟩⟩)))

end Refine.Freshet.Whole.Raw
