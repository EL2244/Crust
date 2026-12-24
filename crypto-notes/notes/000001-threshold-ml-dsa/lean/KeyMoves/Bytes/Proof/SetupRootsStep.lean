import KeyMoves.Bytes.Proof.SetupHeard

/-! # Bytes and symbols: the step of Roots -/
noncomputable section
namespace KeyMoves.Bytes.Setups
open Finset Function Common Classical
open Case hiding str bits value run Key Word Run Setup Stored Work Load Local Named own secret
variable {T : Sorts} {F : Frame T} {X : Case F} {C : Picks (On T)} {i : Bool}

/-- The givers of a run whose lines have no honest owner. -/
def unowned (G : Scene F) (r : Run (On T)) : List ℕ := lines.filter fun g => g ∈ givers G.D r ∧ G.host (r.invite.side false) g = none
/-- The translator has read the keys of `a` out of the bytes `w`. -/
def Opened (X : Case F) (b : Book F) (k : Key (On T)) (w a : Wrap (On T)) (e : Book F) : Prop := a.stream = k ∧
  List.Forall₂ (fun y x => X.Key b (.own (bits y.1 ^^^ X.str (.pad k y.2))) x ∧ (Made x → e.Has (.key x))) w.keys.zipIdx a.keys ∧ ∀ y ∈ w.keys.zipIdx, e.Has (.pad k y.2)

theorem form_roots {b : Book F} (f : X.Fine b) {s c : State (On T)} {e p n part r K kind I y} (run : (c.place p).runs n = some r) (hI : r.invite = .setup K kind I)
    (hy : X.G.D.forest K kind r.sets.1 = y) (h₁ : ∀ l ∈ rising (r.sets.1.erase r.me.index), ∃ w, (r.entry X.G.D y l).2 = X.G.H w ∧ b.Has (.hash w))
    (h₂ : ∀ W ∈ y.members.filter (r.me.index ∉ ·), b.Has (.mark r.rid W (r.node W)))
    (h₃ : ∀ l ∈ rising (r.sets.1.erase r.me.index), b.Has (.print r.rid (min r.me.index l) (max r.me.index l) (r.pairKey X.G.D l))) :
    X.Says C i b c e (Tr.form X.G s c.veil (.roots p n part)) fun a e' => a = (rising (r.sets.1.erase r.me.index)).map (fun l => X.dig (r.entry X.G.D y l).2) ++
      (y.members.filter (r.me.index ∉ ·)).map (fun W => X.str (.mark r.rid W (r.node W))) ++ (rising (r.sets.1.erase r.me.index)).map (fun l =>
        X.str (.print r.rid (min r.me.index l) (max r.me.index l) (r.pairKey X.G.D l))) ∧ ∀ σ, False → b.Has σ → Prompt σ → e'.book.Has σ := by
  subst hy
  simp only [Tr.form, veil_runs, run, Option.map_some, Option.elim_some, show r.veil.invite = .setup K kind I from hI]
  refine (Says.mapM (j := fun l => X.dig (r.entry X.G.D _ l).2) (Q := fun _ _ => True) (fun _ => .true) fun e' _ l m => ?_).bind fun a₁ e₁ _ c₁ =>
    (Says.mapM (j := fun W => X.str (.mark r.rid W (r.node W))) (Q := fun _ _ => True) (fun _ => .true) fun e' _ W m =>
      (Says.get f (h₂ W m) trivial nofun).mono fun _ _ _ q => ⟨q.1, trivial⟩).bind fun a₂ e₂ _ c₂ =>
    (Says.mapM (j := fun l => X.str (.print r.rid (min r.me.index l) (max r.me.index l) (r.pairKey X.G.D l))) (Q := fun _ _ => True) (fun _ => .true) fun e' _ l m =>
      (Says.get f (h₃ l m) trivial nofun).mono fun _ _ _ q => ⟨q.1, trivial⟩).bind fun a₃ e₃ _ c₃ => .pure fun _ _ => ⟨by rw [c₁.1, c₂.1, c₃.1]; rfl, nofun⟩
  obtain ⟨w, a, c⟩ := h₁ l m
  show X.Says C i _ _ _ (Tr.digest X.G (r.entry X.G.D (X.G.D.forest K kind r.sets.1) l).2) _
  rw [a, dig_H]; exact Says.digest f c
set_option maxHeartbeats 800000 in
theorem roots_step {k u s s' tr e ev p n} {part w part' : ℕ → Wrap (On T)} (b : X.Base C k u s s' tr) (pub : X.Pub u.book e s')
    (hw : ∀ g ∈ lines, X.Stays u.book (·.wrap X.G (part g)) (w g)) (hp : ∀ r' ∈ (s'.place p).runs n, ∀ g, if g ∈ unowned X.G r' then
      Opened X u.book (r'.stream X.G.D g g r'.me.index) (part g) (part' g) e.book else part' g = w g) :
    X.Steps C i k u s s' tr (.roots p n part) (.roots p n w) (.roots p n part') ev (heeds X.G.D s'.veil (.roots p n w)) := fun pr => by
  refine ⟨fun _ _ => False, .intro fun _ f => ?_⟩
  generalize hN : heeds X.G.D s'.veil (.roots p n w) = N at pr ⊢
  simp only [Tr.Capped, not_false_eq_true, and_true, step, KeyMoves.step, roots, KeyMoves.roots, val_bind]
  rw [show ∀ (A : Prop) [Decidable A] (o : Option _) (g : _ → Option (List (Val (On T)) × State (On T))), (if A then o.bind g else none) =
    o.bind fun x => if A then g x else none from fun A _ o g => by cases o <;> simp]
  refine .bind (setupRun_sim b.rel f) ?_
  rintro u₂ ⟨r, K, kind, y⟩ ⟨r', _⟩ - n₂ ⟨live, h3, ⟨I, hI, hI'⟩, rfl, hy⟩
  dsimp only at live h3 hI hI' hy ⊢
  have fine := b.trace.fine (.head live.run')
  have fl := live.rel.fields f
  obtain ⟨r₀, e₀⟩ : ∃ r₀ : Run (On T), r = { r₀ with me := r'.me } := ⟨r, by rw [fl.me]⟩
  have h2 : 2 ≤ r.step := by omega
  have h2' : 2 ≤ r'.step := fl.step ▸ h2
  have hy' : X.G.D.forest (X.G.com K) kind r'.sets.1 = y := by rw [hy, fl.sets, Scene.com_forest]
  have side : r'.invite.side false = X.G.com K := by rw [hI']; rfl
  have gv : givers X.G.D r' = r'.givers y := by simp only [givers, hI', hy']; rfl
  have inl {g} (m : g ∈ r'.givers y) : g ∈ lines := (cast_length fine).2.2.2.1 g (mem_rising.1 (List.mem_filter.1 m).1)
  replace hp := hp r' live.run'
  have bad {g} (m : g ∈ r'.givers y) (h : X.G.host (X.G.com K) g = none) := (if_pos (by simp [unowned, gv, side, inl m, m, h])).mp (hp g)
  have good {g} (h : X.G.host (X.G.com K) g ≠ none) : part' g = w g := (if_neg (by simp [unowned, side, h])).mp (hp g)
  have len {g} (m : g ∈ r'.givers y) : (part' g).keys.length = (part g).keys.length := by
    by_cases h : X.G.host (X.G.com K) g = none
    · simpa using (bad m h).2.1.length_eq.symm
    · rw [good h, ← hw g (inl m) _ le_rfl f, wrap_length]
  have covers {g} (m : g ∈ r'.givers y) (h : (w g).stream = r'.stream X.G.D g g r'.me.index) {c} (l : u.book ≤ c) (fc : X.Fine c) : c.Covers X.G (part g) (w g) := by
    have e : c.wrap X.G (part g) = w g := hw g (inl m) c l fc
    exact e ▸ wrap_covers (by rw [e, h]; nofun)
  obtain rfl : heed r' 2 ((r'.givers y).map fun g => (⟨false, g⟩, .part (w g))) = N := by
    rw [← hN]; simp only [heeds, veil_runs, live.run', Option.map_some, Option.elim_some, heed_veil, givers_veil, gv]
  simp only [val_guard, val_pure, ← fl.sets]
  subst e₀
  dsimp only
  have known {g} (h : X.G.host (X.G.com K) g = none) {x x'} (a : r'.Hears X.G.D s' 2 ⟨false, g⟩ x) : r'.Hears X.G.D s' 2 ⟨false, g⟩ x' :=
    let ⟨o, ho, c, hc, _⟩ := a; ⟨o, ho, c, hc, .inl (tagKey_known fine (l := ⟨false, g⟩) side ho h)⟩
  have eqv : (∀ g ∈ r'.givers y, (part' g).stream = r'.stream X.G.D g g r'.me.index ∧ (part' g).keys.length = (y.part r'.sets.1 g r'.me.index).length ∧
      s'.Wrapped X.G.D (part' g) ∧ r'.Hears X.G.D s' 2 ⟨false, g⟩ (.part (part' g))) ↔ (∀ g ∈ r'.givers y, (part g).keys.length = (y.part r'.sets.1 g r'.me.index).length) ∧
      ∀ g ∈ r'.givers y, r'.Hears X.G.D s' 2 ⟨false, g⟩ (.part (w g)) := by
    refine ⟨fun h => ⟨fun g m => len m ▸ (h g m).2.1, fun g m => ?_⟩, fun h g m => ?_⟩ <;> by_cases c : X.G.host (X.G.com K) g = none
    · exact known c (h g m).2.2.2
    · exact good c ▸ (h g m).2.2.2
    · refine ⟨(bad m c).1, (len m).trans (h.1 g m), .inr fun x hx => ?_, known c (h.2 g m)⟩
      obtain ⟨_, -, a, d⟩ := right_of (bad m c).2.1 hx
      rcases show Simple x from (a _ le_rfl f).subst f.key_simple with a | ⟨_, rfl⟩
      exacts [pub.open _ (d a), rfl]
    · obtain ⟨a, -, d⟩ := heard_part b.trace live.run' hI' h2' (Option.isSome_iff_ne_none.2 c) (h.2 g m)
      refine good c ▸ ⟨a, good c ▸ (len m).trans (h.1 g m), .inl ?_, h.2 g m⟩
      have cv := covers m a le_rfl f
      obtain ⟨w₀, m₀, e₀, -⟩ := b.sound _ (covered_has f cv (List.getElem?_eq_getElem (cv.2.2.1 ▸ List.length_pos_iff.2 cv.2.1)))
      exact d w₀ m₀ e₀
  rw [ite_split _ _ fun _ => by exact eqv]
  refine .bind (.guard .rfl) fun u₃ _ _ _ n₃ _ => ?_
  have l₃ := n₂.le.trans n₃.le
  have sg : u₃.signed = u.signed := n₃.signed.trans n₂.signed
  have takes : X.G.Takes r'.th r'.me := (takes_iff fine h2' hI').2 (by have := fine_host fine; rw [hI'] at this; simp [Invite.side] at this; simp [this])
  refine .bind ((hears_sim (x := r'.givers y) (g := fun g => (⟨false, g⟩, .part (part g))) (g' := fun g => (⟨false, g⟩, .part (w g))) (live.rel.up l₃) fine h2 ?_
    (sg ▸ pr) fun _ _ _ _ => takes).iff (sg ▸ .rfl)) fun u₄ _ _ hg n₄ _ => ?_
  · rw [Entries, List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    exact fun g m => ⟨rfl, fun c l fc => by simp only [Book.entry, Book.wrapTo, if_pos takes, hw g (inl m) c (l₃.trans l) fc]⟩
  have heard : ∀ g ∈ r'.givers y, r'.Hears X.G.D s' 2 ⟨false, g⟩ (.part (w g)) := by split at hg; exacts [‹_ ∧ _›.2, nomatch hg]
  have keys {g} (m : g ∈ r'.givers y) : ∀ z ∈ (part' g).keys, X.Key u.book (.own (X.bits z)) z := fun z hz => by
    by_cases c : X.G.host (X.G.com K) g = none
    · obtain ⟨_, -, a, -⟩ := right_of (bad m c).2.1 hz
      exact a.bits f ▸ a
    · obtain ⟨a, d, -⟩ := heard_part b.trace live.run' hI' h2' (Option.isSome_iff_ne_none.2 c) (heard g m)
      rw [good c] at hz
      exact covered_key f (covers m a le_rfl f) b.zero.1 hz (d z hz)
  have l₄ := l₃.trans n₄.le
  refine .given (Gives.mapM (l := r'.givers y) (j := fun g => (y.part r'.sets.1 g r'.me.index).zip ((part' g).keys.map fun z => .own (X.bits z))) (Q := fun _ _ => True)
    (fun _ => .true) fun v nv g m => ?_) fun u₅ n₅ _ => ?_
  · refine (stream_gives (live.rel.up (l₄.trans nv.le)) fine h2 b.zero).bind fun v₁ m₁ a₁ => ?_
    have lv := (l₄.trans nv.le).trans m₁.le
    by_cases c : X.G.host (X.G.com K) g = none
    · refine ((cover_open (key_of a₁ m₁.wf.fit) fun z hz => Book.Has.up ?_ lv).eq (map_rel ((bad m c).2.1.imp fun _ _ a => congrArg _ (a.1.bits f)))).bind fun _ _ _ => .pure trivial
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 ((bad m c).2.2 z hz)
      simp [Book.Has, pub.le _ _ hx]
    · have a := (heard_part b.trace live.run' hI' h2' (Option.isSome_iff_ne_none.2 c) (heard g m)).1
      rw [good c]
      exact (cover_back (by rw [a]; exact key_of a₁ m₁.wf.fit) (covers m a lv m₁.fine)).bind fun _ _ _ => .pure trivial
  have l₅ := l₄.trans n₅.le
  let node' := r'.nodeKey X.G.D y (r'.came y part') (y.nodes.length + 1)
  refine .given (Gives.mapM (j := fun W => (W, Key.own (X.bits (node' W)))) (fun _ => .stays) fun v nv W _ =>
    (nodeKey_gives (came' := r'.came y part') (live.rel.up (l₅.trans nv.le)) fine h2 b.zero (fun W => lookup_keys (R := fun a a' => a = .own (X.bits a') ∧ X.Key v.book a a')
      ?_ ⟨rfl, stays_zero b.zero.1⟩ W) _ W).map _) fun u₆ n₆ q₆ => ?_
  · rw [← List.flatMap_def]
    simp only [List.zip_map_right, ← List.map_flatMap]
    rw [List.forall₂_map_left_iff, List.forall₂_same]
    intro z hz
    obtain ⟨g, m, hz⟩ := List.mem_flatMap.1 hz
    exact ⟨rfl, rfl, (keys m _ (List.of_mem_zip hz).2).up (l₅.trans nv.le)⟩
  let node (W : Finset ℕ) : Key (On T) := (((y.nodes.filter (r'.me.index ∉ ·)).map fun W => (W, Key.own (X.bits (node' W)))).lookup W).getD (.own 0)
  have nodes : X.Nodes u₆.book y r'.me.index node node' := fun W a c => by
    have m : W ∈ y.nodes.filter (r'.me.index ∉ ·) := List.mem_filter.2 ⟨a, by simpa using c⟩
    simp only [node]; rw [lookup_self _ m]; exact q₆ W m
  have l₆ := l₅.trans n₆.le
  have rid := fl.rid h2
  refine .given (Gives.mapM (j := fun W => X.str (.mark r'.rid W (node' W))) (fun _ => .has _) fun v nv W m => mark_gives (k := node W) ((nodes W (mem_members (List.mem_filter.1 m).1)
    (by simpa using (List.mem_filter.1 m).2)).up nv.le) (rid.up (l₆.trans nv.le))) fun u₇ n₇ q₇ => ?_
  have l₇ := l₆.trans n₇.le
  refine .given (Gives.mapM (j := fun l => X.str (.print r'.rid (min r'.me.index l) (max r'.me.index l) (r'.pairKey X.G.D l))) (fun _ => .has _) fun v nv l _ =>
    (pairKey_gives (live.rel.up (l₇.trans nv.le)) fine h2 b.zero).bind fun v₁ m₁ a₁ =>
      print_gives (key_of a₁ m₁.wf.fit) (rid.up ((l₇.trans nv.le).trans m₁.le))) fun u₈ n₈ q₈ => ?_
  have l₈ := l₇.trans n₈.le
  let r₄ : Run (On T) := { r' with step := 4, node := node' }
  refine .given (Gives.mapM (j := fun l => ((r₄.entry X.G.D y l).1, X.dig (r₄.entry X.G.D y l).2)) (Q := fun l b => ∃ w, (r₄.entry X.G.D y l).2 = X.G.H w ∧ b.Has (.hash w))
    (fun _ _ _ l ⟨w, a, c⟩ => ⟨w, a, c.up l⟩) fun v nv l _ => entry_gives (m := 4) (live.rel.up (l₈.trans nv.le)) fine h2 b.zero
      fun W a c => (nodes W a c).up ((n₇.le.trans n₈.le).trans nv.le)) fun v nv qv => .of (.intro fun _ fv => .pure ?_)
  have lv := l₈.trans nv.le
  refine ⟨rfl, (b.rel.up fv lv).putRun (.some (run_setStep (live.rel.up lv) h2 (by omega) fun _ _ _ e _ => ?_)), fun z m => lv.2 ((b.sealed z).2 m), nofun, .inl nofun,
    by simp, by simp [Case.signs, nv.signed, n₈.signed, n₇.signed, n₆.signed, n₅.signed, n₄.signed, sg], 
    (rising (r'.sets.1.erase r'.me.index)).map (fun l => X.dig (r₄.entry X.G.D y l).2) ++ (y.members.filter (r'.me.index ∉ ·)).map (fun W => X.str (.mark r'.rid W (node' W))) ++
      (rising (r'.sets.1.erase r'.me.index)).map fun l => X.str (.print r'.rid (min r'.me.index l) (max r'.me.index l) (r'.pairKey X.G.D l)),
    by simp only [Tr.join, State.putRun_logs, List.drop_length, Case.signs, List.append_nil, List.map_map]; rfl,
    fun e _ => ?_⟩
  · cases hI.symm.trans e
    exact hy ▸ fun W a c => (nodes W a c).up ((n₇.le.trans n₈.le).trans nv.le)
  exact form_roots fv (r := r₄) (by rw [State.putRun_self]; exact update_self ..) hI' hy' qv (fun W m => (q₇ W m).up (n₈.le.trans nv.le)) fun l m => (q₈ l m).up nv.le

end KeyMoves.Bytes.Setups
