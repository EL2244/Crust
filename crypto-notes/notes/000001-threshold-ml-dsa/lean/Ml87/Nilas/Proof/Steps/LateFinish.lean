import Ml87.Nilas.Proof.Steps.LateOpen
-- A copy of `Nilas.Proof.Steps.LateFinish` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Finish and Answer -/
noncomputable section
namespace Nilas.Steps
open Common Common.Hop ShortLived Classical Function Finset Nilas.Plan
open scoped ENNReal
variable {P : Params} {I : SigScheme Bytes fun _ => Out} {U : ℕ} {g : Table P I} {u ℓ : ℕ} {X : ℕ → ℕ → Prop}
  {s : Held P I} {c : VBox P U} {d : Desk P I} {st : ShortLived.State (signer P)} {r r' : Run I.PK P.b} {ρ : Type}

/-- The turned pads add up to the others' sum and the turned own pad, if each opened place gives the pad of its digest. -/
theorem turned_at {S : Type} [CommRing S] {val : ℕ → Seed → Dig × Vec 8 S} {pad : ℕ → Dig → Vec 8 S} {seats : List ℕ}
    {ops : List Seed} {ds : List Dig} {i : ℕ} {own : Vec 8 S} (r : Fin 128 → ZMod 512) (rise : seats.Pairwise (· < ·))
    (mem : i ∈ seats) (len : ops.length = seats.length) (hd : ((seats.zip ops).map fun x => val x.1 x.2).map (·.1) = ds)
    (other : ∀ x ∈ seats.zip ops, x.1 ≠ i → (val x.1 x.2).2 = pad x.1 (val x.1 x.2).1)
    (mine : ∀ op, ops[seats.idxOf i]? = some op → (val i op).2 = own) :
    turned r (((seats.zip ops).map fun x => val x.1 x.2).map (·.2)) =
      othersOf pad seats ds r (seats.idxOf i) + rot (turn r (seats.idxOf i)) own := by
  let val' (j : ℕ) (op : Seed) : Dig × Vec 8 S := if j = i then val j op else ((val j op).1, pad j (val j op).1)
  have e : ((seats.zip ops).map fun x => val x.1 x.2) = (seats.zip ops).map fun x => val' x.1 x.2 :=
    List.map_congr_left fun x m => by
      by_cases k : x.1 = i
      · exact (if_pos k).symm
      · show _ = if x.1 = i then _ else _
        rw [if_neg k]; exact Prod.ext rfl (other x m k)
  rw [e] at hd ⊢
  exact turned_eq r rise mem len hd (fun j op k => by simp only [val', if_neg k]) fun op k => by
    simp only [val', if_true]; exact mine op k
/-- A clean look away from the guessed run's place finds the pad that `toCore` takes for the digest. -/
theorem pad_clean (h : Match g X u s c d st) (hr : s.2.runs u = some r) {x : Label} {op} (ne : x.place ≠ r.i)
    (k : ∀ pad, ⟨x, (cellAt g c.cells (x, op)).1, pad⟩ ∈ c.known → pad = (cellAt g c.cells (x, op)).2) :
    (cellAt g c.cells (x, op)).2 = padNow g d x (cellAt g c.cells (x, op)).1 := by
  rw [padNow]
  cases e : d.pads (x, (cellAt g c.cells (x, op)).1) with
  | some pd => exact (k pd (h.kept _ _ _ e)).symm
  | none =>
    cases e' : c.cells (x, op) with
    | none => rw [cellAt, e']; rfl
    | some v =>
      rw [cellAt, e'] at e
      rcases h.known x v.1 v.2 (h.written x op v.1 v.2 e') with m | ⟨q, hq, p⟩
      · rw [show d.pads (x, v.1) = none from e] at m; cases m
      · cases hr.symm.trans hq; exact absurd p ne
theorem own_digest {α : Type} {S : List ℕ} {i : ℕ} {ops : List Seed} {op} {val : ℕ × Seed → Dig × α} {ds cm} (mem : i ∈ S)
    (k : ops[S.idxOf i]? = some op) (hd : ((S.zip ops).map val).map (·.1) = ds) (own : ds[S.idxOf i]? = some cm) :
    (val (i, op)).1 = cm ∧ (i, op) ∈ S.zip ops := by
  have := congrArg (·[S.idxOf i]?) hd
  simp only [List.getElem?_map, zip_own mem k, Option.map_some] at this
  exact ⟨Option.some.inj (this.trans own), List.mem_of_getElem? (zip_own mem k)⟩
theorem via_onRun {α : Type} {G : State P I} (hr : G.runs ℓ = some r) (hp : r.p ∉ G.corrupt) (keys)
    (f : Run I.PK P.b → Code I.PK P.b (Result I.PK P.b α)) : (onRun P I ℓ G f).via (signing P I keys) =
      (fun x => (x.1, { G with runs := update G.runs ℓ (some x.2) })) <$> f r := by
  rw [onRun, hr]
  dsimp only
  rw [if_neg hp, Hop.via_bind, lift_via]; rfl
theorem onRun_off {α : Type} {G : State P I} (h : ∀ r, G.runs ℓ = some r → r.p ∈ G.corrupt)
    (f : Run I.PK P.b → Code I.PK P.b (Result I.PK P.b α)) : onRun P I ℓ G f = pure (.error .state, G) := by
  rw [onRun]; split
  next r e => rw [if_pos (h r e)]
  · rfl
theorem Match.off (h : Match g X u s c d st) (k : ∀ r, s.2.runs ℓ = some r → r.p ∈ s.2.corrupt) :
    ∀ r, d.g.runs ℓ = some r → r.p ∈ d.g.corrupt := fun r' e => by
  cases hr : s.2.runs ℓ with
  | none => rw [h.none hr] at e; cases e
  | some r =>
    obtain ⟨q, e', w⟩ := h.pair hr
    cases e.symm.trans e'
    rw [h.same.2.1, show r'.p = r.p from (congrArg Run.p w :)]; exact k r hr
theorem Grows.refl (d : Desk P I) (G : State P I) : Grows ℓ c c d { d with g := G } :=
  ⟨fun _ _ => rfl, fun _ m => m, fun _ m => m, fun _ _ => rfl, fun _ m => m, fun _ _ => ⟨rfl, fun _ => rfl⟩⟩
/-- A step of run `ℓ` that changes its two records and nothing else. -/
theorem Match.record (h : Match g (Exposed s.2) u s c d st) (hr : s.2.runs ℓ = some r) (hp : r.p ∉ s.2.corrupt) {q q'}
    (k : r.Later q ∧ (r.Good P → q.Good P)) (m : r.made ≤ q.made) (w : wipe q' = wipe q)
    (other : ℓ ≠ u → Other (fun _ => False) s.1.1 ℓ q q' c d) (live : ℓ = u → ∃ D msgs, Live g u s.1.1 q s.2.log c d st D msgs) :
    Match g (Exposed { s.2 with runs := update s.2.runs ℓ (some q) }) u (s.1, { s.2 with runs := update s.2.runs ℓ (some q) }) c
      { d with g := { d.g with runs := update d.g.runs ℓ (some q') } } st := by
  refine h.put (log := s.2.log) (next := s.2.next) (q' := q') (fun _ e => by cases hr.symm.trans e; exact ⟨k.1.i, m⟩)
    ⟨(h.good ℓ r hr).1, le_rfl, k.2 (h.good ℓ r hr).2⟩ (k.1.p ▸ h.below ℓ r hr) w (by rw [← h.same.2.2.1, ← h.same.2.2.2])
    h.cells (.refl d _) (fun _ m => .inl m) (fun _ _ _ _ e => .inl e) (fun _ _ _ e => .inl e) (fun _ _ _ m => .inl m)
    (fun _ => le_rfl) exposed_put (fun ne => ⟨rfl, rfl, ?_⟩) fun e => ?_
  · obtain ⟨a1, a2, a3, a4, a5⟩ := (other ne).free (fun _ => id)
      (not_exposed (G := { s.2 with runs := update s.2.runs ℓ (some q) }) (update_self ..) (k.1.p ▸ hp))
    exact ⟨a1, a2, a3, a4, a5⟩
  · obtain ⟨D, msgs, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := live e
    exact ⟨D, msgs, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩

/-! ## Finish -/
/-- The vouch, after the step. -/
def vouching (keys : List (I.PK × I.SK)) (p : ℕ) : Except Abort Bytes → Code I.PK P.b (Except Abort I.Sig)
  | .ok m => (fun σ => σ.elim (.error .identity) .ok) <$> signing P I keys (.inr (p, m))
  | .error e => pure (.error e)
theorem finish_code {G : State P I} (hr : G.runs ℓ = some r) (hp : r.p ∉ G.corrupt) (a keys ops) :
    (host P I a (.finish ℓ ops) G).via (signing P I keys) = finish P a ops r >>= fun x =>
      (·, { G with runs := update G.runs ℓ (some x.2) }) <$> vouching keys r.p x.1 := by
  simp only [host, Hop.via_bind, via_onRun hr hp, bind_map_left, hr, Option.elim_some]
  refine congrArg _ (funext fun x => ?_)
  cases x.1 with
  | error e => rfl
  | ok m => simp only [vouching, Hop.via_bind, signBy, via_call, Functor.map_map, Hop.via_pure, bind_pure_comp, Hop.via_map]
theorem asked_finish {o : (x : Point I.PK P.b) → x.Ans} {a ops k} (ho : r.opened = some k) (ht : r.key = none)
    (len : ops.length = P.T) {x} (m : x ∈ k.S.zip ops) : .share r.h x.1 x.2 ∈ asked o (finish P a ops r) := by
  rw [finish, ho, ht]
  dsimp only
  rw [if_neg (not_not.2 len), asked_bind]
  exact List.mem_append_right _ (asked_mapM o _ m (List.mem_singleton_self _))
theorem follows_finish (h : Match g (Exposed s.2) u s c d st) (ℓ ops) :
    Follows g u s.1.1 (left g u (boxHost P I U (.finish ℓ ops) s) c)
      (right' g (coreHost P I U u s.1.1 (.finish ℓ ops) d) (s.1.1, st)) := by
  simp only [boxHost, coreHost]
  by_cases off : ∀ r, s.2.runs ℓ = some r → r.p ∈ s.2.corrupt
  · exact follows_plain h (K := pure ()) (fun _ => (.error .state, s.2)) (fun _ => (.error .state, d.g))
      (by rw [host, onRun_off off]; rfl) (by rw [host, onRun_off (h.off off)]; rfl) fun _ _ L => ⟨rfl, h.flag L⟩
  obtain ⟨r, hr, hp⟩ : ∃ r, s.2.runs ℓ = some r ∧ r.p ∉ s.2.corrupt := by simpa using off
  obtain ⟨r', hr', w⟩ := h.pair hr
  have wp : r'.p = r.p := (congrArg Run.p w :)
  obtain ⟨L, el, cl⟩ := left_eval g u (noDraw_finish (a := s.1.1) ops r) c
  obtain ⟨same, wq⟩ := both (o := seen g c.cells) (m := id) (m' := id) (finish_wipe (a := s.1.1) ops) w
  rw [plain, Plan.step, finish_code hr hp, _root_.map_bind, Hop.via_bind, left_bind, el, PMF.pure_bind, right_generic,
    show signing P I d.g.keys = signing P I s.1.2 from congrArg _ (h.same.1.trans h.keys.symm), finish_code hr' (by rw [h.same.2.1, wp]; exact hp), fixed_bind, h.cells, fixed_eval _ (noDraw_finish ops r'), PMF.pure_bind,
    wp, show (eval (seen g c.cells) (finish P s.1.1 ops r')).1 = _ from same, Functor.map_map]
  by_cases l : L
  · exact follows_lost l
  have kp := (leaves_fixed (seen g c.cells) (keeps_finish (a := s.1.1) ops r) _
    (by rw [fixed_eval _ (noDraw_finish ops r), PMF.mem_support_pure_iff])).1
  have M := (h.flag L).record hr hp kp (q' := (eval (seen g c.cells) (finish P s.1.1 ops r')).2) ?_ wq (fun ne => ?_) fun e => ?_
  · exact follows_code (c := { c with lost := L }) (K := vouching s.1.2 r.p _) (fun y => (y, _)) (fun y => (y, _))
      fun y _ L' => ⟨rfl, M.flag L'⟩
  · rcases eval_finish (a := s.1.1) (seen g c.cells) ops r with ⟨e, he⟩ | ⟨_, -, -, -, -, he⟩ <;> rw [he]
  · obtain ⟨a1, a2, a3, a4, a5⟩ := (h.others ℓ r r' ne hr hr').free (Y' := fun _ => False) (not_exposed hr hp) fun _ => id
    rcases eval_finish (a := s.1.1) (seen g c.cells) ops r with ⟨e, he⟩ | ⟨_, -, -, -, -, he⟩ <;>
      rcases eval_finish (a := s.1.1) (seen g c.cells) ops r' with ⟨e, he'⟩ | ⟨_, -, -, -, -, he'⟩ <;> rw [he, he'] <;>
      exact ⟨a1, a2, a3, a4, a5⟩
  subst e
  obtain ⟨D, msgs, lv⟩ := (h.flag L).live r hr
  refine ⟨D, msgs, ?_⟩
  rcases eval_finish (a := s.1.1) (seen g c.cells) ops r with ⟨e, he⟩ | ⟨o, ho, k0, len, hd, he⟩
  · rw [he]; exact lv
  rw [he]
  obtain ⟨a1, a2, a3, a4, pd, a5, a6, -⟩ := lv.opened o ho
  obtain ⟨sl, rise, -, mem⟩ := ((h.good ℓ r hr).2.2.2 o ho).1
  have clean (x) (m : x ∈ o.S.zip ops) := (cl l).2 _ (asked_finish ho k0 len m)
  have key := turned_at (val := fun j op => cellAt g c.cells (.share r.h j, op)) (pad := fun j => padNow g d (.share r.h j))
    (own := pd) o.r rise mem (len.trans sl.symm) hd (fun x m ne => pad_clean h hr ne (clean x m)) fun op k =>
      let ⟨e, m⟩ := own_digest mem k hd a1; (clean _ m pd (by rw [show (cellAt g c.cells (.share r.h r.i, op)).1 = r.cm from e]; exact a5)).symm
  have c0 := lv.early k0
  refine ⟨fun c => (by rw [ho] at c; cases c), fun o' c => ?_, lv.nonces, lv.slots, lv.unused, lv.light,
    lv.ledger, fun c => (nomatch c), fun v _ => ⟨fun k e c => ?_, fun m => by simp [c0]⟩⟩
  · obtain rfl := Option.some.inj (ho.symm.trans c)
    refine ⟨a1, a2, a3, a4, pd, a5, a6, fun t c => ?_⟩
    cases c
    rw [a6, keyOf, sub_sub]
    exact congrArg (fun z => some (o.sum - z)) key.symm
  · rw [lv.unused k (by omega)] at c; cases c
end Nilas.Steps
