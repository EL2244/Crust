import MoulinCores.Proof.Engine.Loose
import MoulinCores.Proof.Engine.SimEnginePass
import SeedEngine.Lemmas.Main

/-! # The adversary's calls of the functionality beside the entries: both sides agree -/
noncomputable section
namespace MoulinCores.Run.Over.Quiet
variable [Draws]
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Circuits Frame
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {N : Counts} {X : F.Rules C C'} {key : Key}
variable {s₁ : Vec 5 ℤ} {f g : (F.setting C C').Func} {T : Tab (ZV F C C')} {rid : F.Dg} {B B' : (F.setting C C').Record} {o : F.Order}

/-! ## What shows on both sides -/
theorem streams_off (S : Sound X s₁ f T) (t : Twin s₁ f g) (e : f.records rid = some B) {U} (h : U ≠ C') {P} :
    f.streams P rid U = g.streams P rid U := by
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 (S.known rid B e)
  simp only [Func.streams, pick, plus_eq, ← t.known, hk, Option.getD_some]
  exact (if_neg h).trans (if_neg h).symm
theorem shown_attempts (h : o.program = .attempts) (t s) : shown o t s = 0 := by
  have a (i) : ¬ o.Has .nonces i := fun u => nomatch h.symm.trans u.1
  have b (i) : ¬ o.Has .kits i := fun u => nomatch h.symm.trans u.1
  funext y; cases y <;> simp only [shown, a, b, if_false] <;> rfl
theorem shown_eq (t : Twin s₁ f g) (e : f.records rid = some B) (hx : B.x = .inl o) (J : B.Joined) :
    shown o (f.streams B.req.prog rid) s₁ = shown o (g.streams B.req.prog rid) 0 := by
  by_cases h : o.program = .attempts
  · rw [shown_attempts h, shown_attempts h]
  · exact (t.link rid B o e hx ⟨J, fun u => absurd u h⟩).shown
theorem ties_congr {t t' : F.Streams} (h : ∀ U, U ≠ C' → t U = t' U) (named) : Ties C' o t named ↔ Ties C' o t' named := by
  refine forall_congr' fun c => imp_congr_right fun _ => imp_congr_right fun d => ?_
  have off (U : Sets p.Party p.f) (u : U ∈ ({U | o.dealer c ∉ U.1} : Finset _)) : t U = t' U :=
    h U fun z => (mem_filter.1 u).2 (z ▸ d)
  have a : inputBits C' o t named c = inputBits C' o t' named c := funext fun i => by
    simp only [inputBits, if_pos d]; rw [sum_congr rfl fun U u => by rw [off U u]]
  have b : (tot o t).xi c = (tot o t').xi c := by simp only [tot]; exact sum_congr rfl fun U u => by rw [off U u]
  rw [a, b]
theorem shown_near {P t t'} (n : Near (C := C) (C' := C') P t t') (s) : shown o t' s = shown o t s := by
  have e (U) : (t' U).1 = (t U).1 := (n U).1
  have : tot o t' = tot o t := by simp only [tot, e]
  have nb (a i) : nonceBits o t' a i = nonceBits o t a i := funext fun v => by cases v <;> simp only [nonceBits, this]
  have nx (a) : nonceX o t' a = nonceX o t a := funext fun i => by simp only [nonceX, nb]
  funext y; cases y <;> simp only [shown, nb, nx, this, e]
theorem allows_fit (vs : ValuesShown) (vt : ValuesTerms) (G : Given X) (S : Sound X s₁ f T) (e : f.records rid = some B) (x v) :
    B.Allows (fit (f.streams B.req.prog rid) B rid) x v ↔ B.Allows (f.streams B.req.prog rid) x v := by
  obtain ⟨o, hx, -⟩ := S.request rid B e
  rw [allows_iff vs vt G S e hx, allows_iff vs vt G S e hx, shown_near (near_fit _ B rid), ties_congr fun U u => fit_off _ _ _ u]
theorem lets_congr (R : RecRel B B') (sh P v) : Lets B sh P v ↔ Lets B' sh P v := by
  unfold Lets; rw [R.req, R.named, R.stage, R.given, R.own]
theorem allows_twin (vs : ValuesShown) (vt : ValuesTerms) (G : Given X) (S : Sound X s₁ f T) (S' : Sound X 0 g T) (t : Twin s₁ f g)
    (e : f.records rid = some B) (e' : g.records rid = some B') (R : RecRel B B') (J : B.Joined) (x x' v) :
    B.Allows (f.streams B.req.prog rid) x v ↔ B'.Allows (g.streams B'.req.prog rid) x' v := by
  obtain ⟨o, hx, -⟩ := S.request rid B e
  rw [allows_iff vs vt G S e hx, allows_iff vs vt G S' e' (R.x ▸ hx), ← R.req, shown_eq t e hx J, ties_congr fun U u => streams_off S t e u, ← R.named]
  exact lets_congr R ..

/-! ## Twins after a move -/
theorem twin_link (t : Twin s₁ f g) {f₁ g₁} (M : Move f f₁) (M' : Move g g₁) {rid B o} (e : f₁.records rid = some B) (hx : B.x = .inl o)
    (b : Born B o) : Link C' o (f₁.streams B.req.prog rid) s₁ (g₁.streams B.req.prog rid) := by
  obtain ⟨D, e', k⟩ := M.down e
  obtain ⟨D', e'', -⟩ := t.record e'
  rw [M.streams rid D e', M'.streams rid D' e'', k.req]
  exact t.link rid D o e' (k.x.symm.trans hx) (k.born.1 b)
theorem twin_stand (t : Twin s₁ f g) {i n st st'} (h : StandRel st st') (j m) :
    StandRel (put f.stand i n st j m) (put g.stand i n st' j m) := by
  rw [put_apply (G := F.setting C C'), put_apply (G := F.setting C C')]; split_ifs
  exacts [h, t.stand j m]
theorem twin_note (t : Twin s₁ f g) {D D'} (h : RecRel D D') (rid') :
    Option.Rel RecRel ((f.note rid D).records rid') ((g.note rid D').records rid') := by
  rw [note_records, note_records]; split_ifs
  exacts [.some h, t.records rid']

/-! ## The moves -/
variable {s : F.Home C C'} {c : F.Copy C C'} {w : Wire.State (R := F.rings)}
theorem right_engine (z : (F.setting C C').Adv) (hz : ∀ j m e o, z ≠ .enter j m e o) : served N key (lateMove N X) (.engine z) (c, w) =
    (fun r => (r.1, { c with func := r.2 }, w)) <$> port (adv X z c.func) := by
  have : lateMove N X (.engine z) c = (fun r => (r.1, { c with func := r.2 })) <$> inner (adv X z c.func) := by
    cases z <;> first | rfl | exact (hz _ _ _ _ rfl).elim
  simp only [served, this, serveWire_map, serveWire_inner, Functor.map_map]
theorem left_late (z : (F.setting C C').Adv) (hz : ∀ j m e o, z ≠ .enter j m e o) : lateLeft N X key (.engine z) (s, f) =
    (fun r => (r.1, s, r.2)) <$> port (adv X z f) := by
  have : lateLeft N X key (.engine z) (s, f) = left N X key (.engine z) (s, f) := by cases z <;> first | rfl | exact (hz _ _ _ _ rfl).elim
  rw [this, left_engine _ z hz]
/-- What a call with no draw must give. -/
def Both (N : Counts) (X : F.Rules C C') (key : Key) (s : F.Home C C') (c : F.Copy C C') (w : Wire.State (R := F.rings)) (T : Tab (ZV F C C'))
    (f₁ g₁ : (F.setting C C').Func) : Prop := Rel N X key ((s, f₁), T) (({ c with func := g₁ }, w), T)
theorem agree_pure {z : (F.setting C C').Adv} (hz : ∀ j m e o, z ≠ .enter j m e o)
    (h : ∀ s f c w T, Rel N X key ((s, f), T) ((c, w), T) → ∃ a f₁ g₁, adv X z f = pure (a, f₁) ∧
      adv X z c.func = pure (a, g₁) ∧ Both N X key s c w T f₁ g₁) : Agree N X key (.engine z) :=
  agree_of fun s f c W V y T R => by
    obtain ⟨a, f₁, g₁, e, e', r⟩ := h s f c (W, V, y) T R
    rw [left_late z hz, right_engine z hz, e, e']
    exact Coupled.pure ⟨rfl, r⟩
variable (R : Rel N X key ((s, f), T) ((c, w), T))
include R
theorem both_same : Both N X key s c w T f c.func := R
theorem both_stand {i n st v} (h : Turns f i n st) (h' : Turns c.func i n st) :
    Both N X key s c w T (restand f i n st v) (restand c.func i n st v) :=
  rel_move R (move_stand h v) (sound_stand R.sound h v) (sound_stand R.copy h' v)
    { R.twin with went := rfl, stand := twin_stand R.twin (StandRel.refl st) }
theorem both_fail {i n rid} (h : f.stand i n = .joined rid ∨ ∃ r, f.stand i n = .going rid r) :
    Both N X key s c w T { f with stand := put f.stand i n .over } { c.func with stand := put c.func.stand i n .over } := by
  have e : f.stand i n = c.func.stand i n := (R.twin.stand i n).eq (.inl fun o u => by rcases h with h | ⟨_, h⟩ <;> cases h.symm.trans u)
  have := both_stand R (v := f.went) (.inl ⟨rfl, rid, h⟩) (.inl ⟨rfl, rid, e ▸ h⟩)
  unfold restand at this
  have hw : f.went = c.func.went := R.twin.went
  rwa [hw, ← show f.went = c.func.went from hw, show ({ c.func with stand := put c.func.stand i n .over, went := f.went } : (F.setting C C').Func) =
    { c.func with stand := put c.func.stand i n .over } by rw [hw]] at this
omit R

theorem agree_hash (z) : Agree N X key (.engine (.hash z)) := agree_of fun s f c W V y T R => by
  rw [left_late (.hash z) nofun, right_engine (.hash z) nofun]
  simp only [adv, adversary, port_map, Functor.map_map]
  exact coupled_same_map _ fun r _ k => ⟨rfl, R.grow k⟩
theorem agree_fix (k) : Agree N X key (.engine (.fix k)) := agree_pure nofun fun s f c w T R =>
  ⟨(), fixed f k, fixed c.func k, rfl, rfl, rel_move R (move_fix R.sound k) (sound_fix R.sound k) (sound_fix R.copy k)
    { R.twin with
      known := by simp only [fixed, show f.known = c.func.known from R.twin.known]
      link := fun _ _ _ => twin_link R.twin (move_fix R.sound k) (move_fix R.copy k) }⟩
theorem store_points (G : Given X) (z : Stored F) {j} (hj : j ∈ C) (k l) :
    Store.at (G := F.setting C C') (storeOf 0 z.blank) (some j) k l = Store.at (G := F.setting C C') (storeOf s₁ z) (some j) k l := by
  have w := G.setting.within hj
  obtain ⟨short, tags⟩ := z
  cases k with
  | short n =>
    have z (v) := (fills _ _ F.short.pts _ (F.short.isSlot l.1) C'.1 v (short l)).2.1 j w
    by_cases e : n.val = 16 <;>
      simp only [Store.at, storeOf, Stored.blank, e, if_true, if_false, Option.map_some, Option.getD_some, Option.map_none, z]
  | low =>
    have z (v y) := (fills _ _ F.F.pts _ (F.F.isSlot default) C'.1 v y).2.1 j w
    cases tags <;> simp only [Store.at, storeOf, Stored.blank, Option.map_some, Option.getD_some, Option.map_none, z]
  | high =>
    have z (v y) := (fills _ _ F.K.pts _ (F.K.isSlot l.1) C'.1 v y).2.1 j w
    cases tags <;> simp only [Store.at, storeOf, Stored.blank, Option.map_some, Option.getD_some, Option.map_none, z]
  | _ => exact l.elim
theorem agree_points (G : Given X) : Agree N X key (.engine .points) := agree_pure nofun fun s f c w T R => by
  refine ⟨_, f, c.func, rfl, congrArg (fun a => pure (a, c.func)) (funext fun j => ?_), R⟩
  split_ifs with hj
  · rcases R.twin.store with ⟨a, b⟩ | ⟨short, a, b⟩
    · exact congrArg (Store.at · (some j)) (b.trans a.symm)
    · show Store.at c.func.store (some j) = Store.at f.store (some j)
      rw [show c.func.store = _ from b, show f.store = _ from a]
      exact funext₂ (store_points G short hj)
  · rfl
theorem agree_go (i n) : Agree N X key (.engine (.go i n)) := agree_pure nofun fun s f c w T R => by
  refine ⟨(), _, _, rfl, rfl, ?_⟩
  have st := R.twin.stand i n
  dsimp only at st
  rcases e : f.stand i n with _ | rid | _ | _ | _ <;> rcases e' : c.func.stand i n with _ | rid' | _ | _ | _ <;> rw [e, e'] at st <;>
    first | exact R | cases st | skip
  obtain ⟨B, a, -⟩ := R.sound.joined i n rid e
  obtain ⟨B', a', k⟩ := R.twin.record a
  dsimp only at a a' ⊢
  simp only [a, a', ← k.joined, ← k.req, ← show f.went = c.func.went from R.twin.went]
  split_ifs with J
  · exact both_stand R (.inr ⟨rid, B, e, a, J, rfl⟩) (.inr ⟨rid, B', e', a', k.joined.1 J, rfl⟩)
  · exact R
theorem agree_name (rid v) : Agree N X key (.engine (.name rid v)) := agree_pure nofun fun s f c w T R => by
  refine ⟨(), _, _, rfl, rfl, ?_⟩
  rcases a : f.records rid with _ | B
  · rw [show c.func.records rid = none from R.twin.record_none a]; exact R
  · obtain ⟨B', a', k⟩ := R.twin.record a
    rw [show c.func.records rid = some B' from a']
    dsimp only
    by_cases h : B.Joined ∧ B.stage < B.req.prog.span
    · have h' : B'.Joined ∧ B'.stage < B'.req.prog.span := ⟨k.joined.1 h.1, by rw [← k.stage, ← k.req]; exact h.2⟩
      rw [if_pos h, if_pos h']
      refine rel_move R (move_name R.sound a h.2 v) (sound_name R.sound a h.2 v) (sound_name R.copy a' h'.2 v) { R.twin with
        records := twin_note R.twin { k with named := ?_, stage := congrArg (· + 1) k.stage }
        link := fun _ _ _ => twin_link R.twin (move_name R.sound a h.2 v) (move_name R.copy a' h'.2 v) }
      simp only [named, k.req, k.stage, k.named]
    · rw [if_neg h, if_neg fun h' => h ⟨k.joined.2 h'.1, by rw [k.stage, k.req]; exact h'.2⟩]; exact R
theorem show_value (vs : ValuesShown) (G : Given X) (S : Sound X s₁ f T) (e : f.records rid = some B) (hx : B.x = .inl o) (x y)
    (r : B.req.prog.round y ≤ B.stage + 1) (h : B.req.prog.Loose y ∨ ∃ how, B.req.prog.Opens y how) :
    let t := Func.streams { f with hid := update f.hid rid (loosened f rid (Draws.tau F rid)) } B.req.prog rid
    B.req.prog.truth (B.hand t) (B.privs x) (B.run t x) y = if B.req.prog.Loose y then Draws.tau F rid y else shown o (f.streams B.req.prog rid) s₁ y := by
  obtain ⟨o', a, b, q, -, -, fair, -⟩ := S.request rid B e
  obtain rfl := Sum.inl.inj (hx.symm.trans a)
  intro t
  split_ifs with l
  · exact Unread.truth_loosened (S.known rid B e) e (by rw [q]; rfl) _ _ _ l
  rw [← shown_near (near_fit _ B rid), ← loosened_streams e (S.known rid B e)]
  have fair := fair t
  unfold Record.run
  change _ = shown o t s₁ y
  generalize hh : B.hand t = hd at fair
  have ht : hd.t = t := hh ▸ rfl
  rw [q] at fair r h l ⊢
  obtain ⟨how, h⟩ := h.resolve_left l
  exact ht ▸ (vs p F C C' X o s₁ hd (B.privs x) B.named B.stage G b fair).1 y how h r
/-- The answer to a call for shown values. -/
def shows (f : (F.setting C C').Func) (rid : F.Dg) (places : Finset F.Spot) : F.Values := fun y => match f.records rid with
  | some r => if h : r.Joined ∧ y ∈ places ∧ r.req.prog.round y ≤ r.stage + 1 ∧ (r.req.prog.Loose y ∨ ∃ how, r.req.prog.Opens y how) ∧ ∃ j x, r.priv j = some x then
      let x := h.2.2.2.2.choose_spec.choose; let t := Func.streams { f with hid := update f.hid rid (loosened f rid (Draws.tau F rid)) } r.req.prog rid
      r.req.prog.truth (r.hand t) (r.privs x) (r.run t x) y else 0
  | none => 0
theorem adv_show (rid places) : adv X (.show rid places) f = pure (shows f rid places, f) := by
  simp only [adv, adversary, map_pure]
  refine congrArg (fun a : F.Values => (pure (a, f) : Prog _ (Hash.Ans _) _)) (funext fun y => ?_)
  unfold shows
  cases f.records rid with
  | none => rfl
  | some r => dsimp only
theorem agree_show (vs : ValuesShown) (G : Given X) (rid places) : Agree N X key (.engine (.show rid places)) :=
  agree_pure nofun fun s f c w T R => by
  refine ⟨_, f, c.func, adv_show .., (adv_show ..).trans (congrArg (fun a : F.Values => pure (a, c.func)) (funext fun y => ?_)), R⟩
  unfold shows
  rcases a : f.records rid with _ | B
  · rw [show c.func.records rid = none from R.twin.record_none a]
  · obtain ⟨B', a', k⟩ := R.twin.record a
    obtain ⟨o, hx, -⟩ := R.sound.request rid B a
    rw [show c.func.records rid = some B' from a']
    dsimp only
    have iff : (B'.Joined ∧ y ∈ places ∧ B'.req.prog.round y ≤ B'.stage + 1 ∧ (B'.req.prog.Loose y ∨ ∃ how, B'.req.prog.Opens y how) ∧
        ∃ j x, B'.priv j = some x) ↔ (B.Joined ∧ y ∈ places ∧ B.req.prog.round y ≤ B.stage + 1 ∧
        (B.req.prog.Loose y ∨ ∃ how, B.req.prog.Opens y how) ∧ ∃ j x, B.priv j = some x) := by
      rw [k.joined, k.req, k.stage]
      simp only [← Option.isSome_iff_exists, k.priv, Option.isSome_map]
    split_ifs with h' h h
    · refine (show_value vs G R.copy a' (k.x ▸ hx) _ y h'.2.2.1 h'.2.2.2.1).trans (.trans ?_ (show_value vs G R.sound a hx _ y h.2.2.1 h.2.2.2.1).symm)
      rw [shown_eq R.twin a hx h.1, k.req]
    · exact absurd (iff.1 h') h
    · exact absurd (iff.2 h) h'
    · rfl
theorem loose_target {L : F.Layout C C'} {y S φ} : (o.program' L).role y ≠ .loose S φ none := fun h => by
  have h' : o.role L y = .loose S φ none := h
  cases y <;> simp only [Order.role] at h' <;> split_ifs at h' <;> cases h'
/-- A pass on fitted streams, with the hidden streams put back. -/
theorem adv_judge (vs : ValuesShown) (vt : ValuesTerms) (G : Given X) (S : Sound X s₁ f T) {i n r x} (st : f.stand i n = .going rid r)
    (e : f.records rid = some B) (b : B.priv i = some x) (g v got y) : adv X (.judge i n (some (g, v, got, y))) f = pure ((),
      if B.Allows (f.streams B.req.prog rid) x v ∧ (B.first.elim (f.made g = none) fun a => a.1 = g) then
        passed f rid B i n x g got ((B.first.map (·.2)).getD y) else { f with stand := put f.stand i n .over }) := by
  have z := loosened_streams e (S.known rid B e)
  simp only [adv, fitted, adversary, st, e, b, z, allows_fit vs vt G S e, map_pure]
  split_ifs <;> rfl
theorem spoil_none (G : Given X) (S : Sound X s₁ f T) (rid) : adversary X.matching (.spoil rid) f = pure (none, f) := by
  simp only [adversary]
  rcases a : f.records rid with _ | B
  · rfl
  · obtain ⟨o, -, -, q, -⟩ := S.request rid B a
    dsimp only
    rw [if_neg fun h => h.1 (by rw [q]; exact G.sealed o)]
theorem judge_still {i n} (h : f.stand i n = .idle ∨ f.stand i n = .over ∨ ∃ u, f.stand i n = .passed u) (v) : adv X (.judge i n v) f = pure ((), f) := by
  rcases h with h | h | ⟨_, h⟩ <;> simp only [adv, fitted, adversary, h, map_pure]
theorem judge_joined {i n} (h : f.stand i n = .joined rid) (v) : adv X (.judge i n v) f = pure ((), { f with stand := put f.stand i n .over }) := by
  simp only [adv, fitted, adversary, h, map_pure]
theorem judge_none {i n r} (h : f.stand i n = .going rid r) : adv X (.judge i n none) f = pure ((), { f with stand := put f.stand i n .over }) := by
  simp only [adv, fitted, adversary, h, map_pure]
theorem agree_judge (vs : ValuesShown) (vt : ValuesTerms) (G : Given X) (i n v) : Agree N X key (.engine (.judge i n v)) :=
  agree_pure nofun fun s f c w T R => by
  have st := R.twin.stand i n
  dsimp only at st
  rcases e : f.stand i n with _ | rid | ⟨rid, r⟩ | _ | _ <;> rcases e' : c.func.stand i n with _ | rid' | _ | _ | _ <;> rw [e, e'] at st <;>
    first
      | exact ⟨(), f, c.func, judge_still (.inl e) v, judge_still (.inl e') v, R⟩
      | exact ⟨(), f, c.func, judge_still (.inr (.inl e)) v, judge_still (.inr (.inl e')) v, R⟩
      | exact ⟨(), f, c.func, judge_still (.inr (.inr ⟨_, e⟩)) v, judge_still (.inr (.inr ⟨_, e'⟩)) v, R⟩
      | cases st | skip
  · exact ⟨(), _, _, judge_joined e v, judge_joined e' v, both_fail R (.inl e)⟩
  have fail := both_fail R (.inr ⟨r, e⟩)
  rcases v with _ | ⟨g, v, got, y⟩
  · exact ⟨(), _, _, judge_none e, judge_none e', fail⟩
  obtain ⟨-, B, a, b, J, -⟩ := R.sound.going i n rid r e
  obtain ⟨B', a', k⟩ := R.twin.record a
  obtain ⟨x, b⟩ := Option.isSome_iff_exists.1 b
  have b' : B'.priv i = some 0 := by rw [k.priv, b]; rfl
  refine ⟨(), _, _, adv_judge vs vt G R.sound e a b .., adv_judge vs vt G R.copy e' a' b' .., ?_⟩
  obtain ⟨o, hx, -, q, -⟩ := R.sound.request rid B a
  have md : c.func.made g = none ↔ f.made g = none := by
    have := congrArg Option.isSome (R.twin.made g)
    simp only [Option.isSome_map] at this
    rw [← Option.not_isSome_iff_eq_none, ← Option.not_isSome_iff_eq_none, this]
  have al := allows_twin vs vt G R.sound R.copy R.twin a a' k J x 0 v
  dsimp only at a a' al ⊢
  simp only [← al, ← k.first, md]
  split_ifs with h
  · have fr : Fresh f B g ((B.first.map (·.2)).getD y) := by
      have := h.2
      rcases u : B.first with _ | z <;> rw [u] at this
      exacts [.inl ⟨u, this⟩, .inr (u.trans (by rw [← show z.1 = g from this]; rfl))]
    have fr' : Fresh c.func B' g ((B.first.map (·.2)).getD y) := fr.imp (fun z => ⟨k.first ▸ z.1, md.2 z.2⟩) fun z => k.first ▸ z
    have hx' : B'.x = .inl o := k.x ▸ hx
    have d := done_of_lets G q J ((allows_iff vs vt G R.sound a hx _ x v).1 h.1)
    have d' := done_of_lets G (k.req ▸ q) (k.joined.1 J) ((allows_iff vs vt G R.copy a' hx' _ 0 v).1 (al.1 h.1))
    have M := move_passed (x := x) (got := got) R.sound e a fr
    have M' := move_passed (x := 0) (got := got) R.copy e' a' fr'
    refine rel_move R M (sound_passed R.sound e a hx fr d) (sound_passed R.copy e' a' hx' fr' d') { R.twin with
      holds := congrArg (fun (z : p.Party → F.Dg → Prop) j g' => z j g' ∨ (j = i ∧ g' = g)) R.twin.holds
      stand := twin_stand R.twin ⟨rfl, funext fun z => ?_⟩
      records := twin_note R.twin { k with first := rfl }
      made := fun g' => ?_
      link := fun _ _ _ => twin_link R.twin M M' }
    · refine (congrFun (R.sound.result_fit valuesLoose G a ..).1 z).trans (.trans ?_ (congrFun (R.copy.result_fit valuesLoose G a' ..).1 z).symm)
      have u := congrFun (pub_run vs G R.sound a hx (f.streams B.req.prog rid) x) z
      have u' := congrFun (pub_run vs G R.copy a' hx' (c.func.streams B.req.prog rid) 0) z
      rw [← shown_eq R.twin a hx J, ← k.named, ← k.stage, ← k.req, ← u] at u'
      show B.req.prog.showing i _ got z = B'.req.prog.showing i (B'.run (c.func.streams B'.req.prog rid) 0) got z
      rw [← k.req]
      unfold Program.showing
      split
      · rename_i hr; rw [q] at hr; exact absurd hr loose_target
      · rfl
      · exact u'.symm
    · show Option.map _ ((passed f rid B i n x g got y).made g') = Option.map _ ((passed c.func rid B' i n 0 g got y).made g')
      rw [passed_made, passed_made]; split_ifs
      · simp only [Option.map_some, Record.outputs, Option.map_map, comp_def, k.req]
      · exact R.twin.made g'
  · exact fail
end MoulinCores.Run.Over.Quiet

namespace MoulinCores.Run
variable [Draws]
open Over.Quiet
theorem simEngine (vs : ValuesShown) (vt : ValuesTerms) : SimEngine := fun _ _ _ _ _ _ _ x G h => by
  rcases x with _ | _ | _ | _ | _ | _ | _ | z <;> try exact h.elim
  cases z with
  | hash z => exact agree_hash z
  | fix k => exact agree_fix k
  | points => exact agree_points G
  | go i n => exact agree_go i n
  | name rid v => exact agree_name rid v
  | «show» rid places => exact agree_show vs G rid places
  | enter => exact h.elim
  | spoil rid => exact agree_pure nofun fun s f c w T R => ⟨none, f, c.func, spoil_none G R.sound rid, spoil_none G R.copy rid, R⟩
  | judge i n v => exact agree_judge vs vt G i n v
end MoulinCores.Run
