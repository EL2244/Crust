import EarnedProperties.Proof.SetsHolder
/-! # Any signer set: each move, and the whole run -/
noncomputable section
namespace EarnedProperties.Sets
open Classical Finset Function Common RimeCapped Row RimeCapped.Counts
open RimeEarned (Price Purse Answer)
open RimeCapped.Any (Party PieceSet Signers Masked Tag Key Checks Keyed nearest)
open RimeEarned.AnySet (Request Purses turned after)
open scoped ENNReal
variable {G : Sharing} {pr : Price} {D : Any.Draws G} {V : PieceSet G} {late : Bool} {a : Rho × Mat} {key : Key (moved G V)} {checks : Checks G}
  {o i : Party G} {T : Tab (Both D V)} {s : State G} {d : Desk G} {t : Any.State (moved G V)} {p : Purses (moved G V) Bytes} {α : Type}

abbrev Low (G : Sharing) (V : PieceSet G) := Any.State (moved G V) × Purses (moved G V) Bytes
variable (pr D V late a key checks o) in
/-- The layer and the static party as one host. -/
def both (m : Move G) (v : Desk G × Low G V) : Prog _ (Both D V) (m.Reply D × Desk G × Low G V) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (layer pr D late a (keyOf V key.shown) checks V o m v.1).serve (host pr D V late a key checks) v.2
variable (pr D V late a key checks) in
def whole (m : Move G) (s : State G) : Prog _ (Both D V) (m.Reply D × State G) := (answer pr D late a (keyOf V key) checks m s).via (split D V)
variable (V) in
/-- A party outside V has fallen, or had a credit copied. -/
def Bad (s : State G) : Prop := ¬ s.fallen ⊆ V.1 ∨ ∃ i ∉ V.1, 0 < (s.seats i).purse.copies
variable (pr late a key checks o T s d t p) in
abbrev Step (m : Move G) : Prop := Follows (lawB D V) (whole pr D V late a key checks m s) (both pr D V late a key checks o m (d, t, p)) T
  (fun r r' _ => r.1 = r'.1 ∧ Rel r.2 r'.2.1 r'.2.2.1 r'.2.2.2) fun r => Bad V r.2
theorem agree (hi : i ∈ V.1) : Agree (keyOf V key) (keyOf V key.shown) i :=
  ⟨fun U n => (update_of_ne (fun e : U = V => n (e ▸ hi)) ..).symm, rfl⟩
theorem noDraw_outer (c) : NoDraw (outer D V c) := by rcases c with _ | _ | _ <;> exact fun _ => trivial
theorem noDraw_split (c) : NoDraw (split D V c) := by
  rcases c with _ | _ | c
  exacts [fun _ => trivial, fun _ => trivial, noDraw_ite (fun _ => trivial) fun _ => trivial]
theorem whole_ask (m : Request G Bytes) : whole pr D V late a key checks (.ask m) s = (fun r => (r.1.1, s.with (target m) ⟨r.1.2.1, r.1.2.2, r.2⟩)) <$>
    ((party pr D late a (keyOf V key) checks m (s.at (target m), (s.seats (target m)).purse)).serve (fun c l => (·, c :: l) <$> call c)
      (s.seats (target m)).calls).via (split D V) := via_map ..
theorem both_holder {m : Request G Bytes} (hi : target m ∉ V.1) : both pr D V late a key checks o (.ask m) (d, t, p) =
    (fun r => (r.1.1, r.1.2, r.2)) <$> (toHolder D a V o m d).serve (host pr D V late a key checks) (t, p) := by rw [both, layer, if_neg hi]
theorem step_of {m : Request G Bytes} (hi : target m ∉ V.1) (hm : ∀ u i, m ≠ .base u (.commit i))
    (h : ∀ T', Grows T T' → Answered pr late a key checks o T' s d t p m) : Step pr late a key checks o T s d t p (.ask m) := by
  rw [Step, whole_ask, both_holder hi]
  refine .replay (noDraw_map _ (noDraw_via (noDraw_serve (fun _ _ => noDraw_map _ (noDraw_call _)) (party_noDraw m hm _) _) noDraw_split)) fun x T' g e => .inr ?_
  rw [ev_map, ev_split] at e
  obtain ⟨y, e', rfl⟩ := Option.map_eq_some_iff.1 e
  have := congrArg (Option.map Prod.fst) e'
  rw [← ev_map, logged, via_self] at this
  obtain ⟨d', v, e1, e2⟩ := h T' g y.1 this
  exact ⟨_, by rw [ev_map, e1]; rfl, rfl, e2 _⟩
variable (R : Rel s d t p)
include R

theorem step_inside (hT : G.ρ.T ≤ G.N) {m : Request G Bytes} (hi : target m ∈ V.1) : Step pr late a key checks o T s d t p (.ask m) := by
  obtain ⟨e1, e2, e3⟩ := R.inside _ hi
  have M : Marks (G := G) (fun | .inr (.inr c) => ¬ Touches V.1 c | _ => false) 0 (· ∈ V.1) := ⟨fun _ => le_rfl, fun _ => le_rfl, fun i hi c h => by
    refine decide_eq_false (not_not.2 ?_)
    cases c <;> simp only [Touches, mem_singleton] at h ⊢
    · exact h ▸ hi
    all_goals rcases h with rfl | rfl; exacts [.inl hi, .inr hi]⟩
  have c := M.party (pr := pr) (D := D) (late := late) (a := a) (key := keyOf V key) (checks := checks) hT m hi (s.at _) e2 (s.seats (target m)).purse
  rw [Nat.zero_mul] at c
  rw [Step, whole_ask, both, layer, if_pos hi, serve_map, routed, atSeat, via_map, Functor.map_map, Functor.map_map, Functor.map_map, e1, R.game.1, R.game.2.1,
    ← party_agree (key := keyOf V key) m (s.at (target m)) fun y hy => agree (e2 y hy), via_serve, via_serve,
    serve_congr_calls (h' := fun c l => Prog.via (outer D V) ((·, c :: l) <$> call c)) (fun z l b => ?_) c]
  · refine .same _ (P := fun r => ∀ y ∈ r.1.2.1.sessions, y.1 ∈ V.1) ?_ fun r _ _ k => .inr ⟨rfl, ⟨rfl, rfl, R.game.2.2⟩, R.low, fun l hl => ?_, R.next, R.fresh, R.copies,
      fun x hx => ?_, fun l hl => ?_⟩
    · simp only [via_map, via_call]
      exact leaves_logged _ (leaves_mono (party_keeps m hi (s.at (target m)) e2 _) fun _ z => z.1.1) _
    · by_cases e : l = target m
      · subst e; simp only [update_self]; exact ⟨trivial, k, e3⟩
      · simpa only [update_of_ne e] using R.inside l hl
    · obtain ⟨l, hl, z⟩ := R.approved x hx
      exact ⟨l, hl, by simpa only [update_of_ne (show l ≠ target m from fun q => hl (q ▸ hi))] using z⟩
    · have H := R.holds l hl
      simp only [update_of_ne (show l ≠ target m from fun q => hl (q ▸ hi))]
      exact ⟨H.len, H.own, H.nodup, H.placed, H.fresh, H.books, H.credit⟩
  · simp only [via_map, via_call]
    rcases z with _ | _ | z
    exacts [rfl, rfl, by rw [split, if_pos (by simpa using b)]; rfl]
theorem step_commit (hi : i ∉ V.1) (c : Bytes) (l : Party G) : Step pr late a key checks o T s d t p (.ask (.base (i, c) (.commit l))) := by
  rw [Step, whole_ask, both_holder hi]
  simp only [toHolder, serve_map, down, serve_call, beside, RimeEarned.AnySet.party, party, RimeEarned.AnySet.turned, target, Functor.map_map]
  by_cases e : l = i <;> simp only [e, ↓reduceIte, Option.elim_none, Option.elim_some]
  swap; · exact .pure ⟨rfl, R.idle hi _⟩
  subst e
  simp only [step, RimeEarned.AnySet.step, Any.answer, R.low.2]
  rcases hg : s.gid with _ | g
  · exact .pure ⟨rfl, R.idle hi _⟩
  simp only [Option.filter_some, hi, not_false_eq_true, decide_true, if_true, Option.elim_some, serve_map, via_map, Functor.map_map, ← commit_eq hi]
  simp only [via_serve, via_map, via_call]
  conv => enter [3]; rw [← logged _ _ (s.seats l).calls, Functor.map_map]
  refine .same _ (leaves_all (P := fun _ => True) (fun _ => trivial) _) fun r _ _ _ => .inr ⟨rfl, ?_⟩
  conv => enter [1]; rw [← hg]
  conv => enter [3]; rw [← hg, ← R.low.2]
  rcases r with ⟨_ | r, k⟩
  · simpa only [Option.map_none, Option.toList_none, List.append_nil, RimeEarned.AnySet.after, Option.isSome_none, Bool.false_eq_true, if_false] using R.idle hi k
  · exact R.born hi r.2 c k
theorem step_holder {m : Request G Bytes} (hi : target m ∉ V.1) : Step pr late a key checks o T s d t p (.ask m) := by
  rcases m with ⟨⟨i, c⟩, m⟩ | ⟨⟨i, c⟩, k, js⟩ | ⟨⟨i, c⟩, v⟩
  · cases m with
    | commit l => exact step_commit R hi c l
    | «open» k S list sums => exact step_of hi nofun fun _ _ => answered_open R hi c S list sums
    | refine k sds es => exact step_of hi nofun fun _ _ => answered_refine R hi c sds es
    | reveal k msg live => exact step_of hi nofun fun _ _ => answered_reveal R hi c msg live
    | expire k => exact step_of hi nofun fun _ _ => answered_expire R hi c
    | sign k sds tags =>
      refine .early (e := (each _ fun l => if l ∈ (d.trace (d.number i k)).S ∩ V.1 then Any.Code.tag D (d.trace (d.number i k)).vw l i else pure (tags l)).via
        (outer D V)) (noDraw_via (noDraw_each fun _ => noDraw_ite (noDraw_tag _ _ _) trivial) noDraw_outer) fun due T' _ e => step_of hi nofun fun T'' g => ?_
      exact answered_sign R hi c sds tags ((ev_outer ..).symm.trans (ev_grows g e))
    | hash y =>
      refine step_of hi nofun fun T' _ r hr => ?_
      obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 ((ev_map ..).symm.trans hr)
      obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 ((ev_map ..).symm.trans hx)
      refine ⟨d, (t, p), ?_, R.idle hi⟩
      rw [toHolder, serve_map, ev_map, ← via_call (route D V o), ev_routed, show ev (tabO T') (call (.inl y)) = some v from hv]; rfl
    | ask z =>
      refine step_of hi nofun fun T' _ r hr => ?_
      obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 ((ev_map ..).symm.trans hr)
      obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 ((ev_map ..).symm.trans hx)
      refine ⟨d, (t, p), ?_, R.idle hi⟩
      rw [toHolder, serve_map, ev_map, ← via_call (route D V o), ev_routed, show ev (tabO T') (call (.inr (.inl z))) = some v from hv]; rfl
    | _ => exact step_of hi nofun fun _ _ r hr => by cases hr; exact ⟨d, (t, p), rfl, R.idle hi⟩
  · exact step_of hi nofun fun _ _ => answered_respond R hi c js
  · exact .lost (.inr ⟨i, hi, by simp only [target, update_self]; exact Nat.succ_pos _⟩)
theorem step_all (hT : G.ρ.T ≤ G.N) (b : ¬ Bad V s) (m : Move G) : Step pr late a key checks o T s d t p m := by
  have same {k g f} {t' : Any.State (moved G V)} (e : t'.key = k ∧ t'.gid = g) (e' : t'.sessions = t.sessions ∧ t'.books = t.books ∧ t'.approved = t.approved) :
      Rel { s with key := k, gid := g, fallen := f } { d with game := { d.game with key := k, gid := g, fallen := f } } t' p :=
    ⟨⟨rfl, rfl, rfl⟩, e, e'.2.1 ▸ R.inside, e'.1 ▸ R.next, R.fresh, R.copies, e'.2.2 ▸ R.approved, fun l hl => let H := R.holds l hl
      ⟨H.len, H.own, H.nodup, fun k h c => let ⟨u, z⟩ := H.placed k h c; ⟨u, z.1, e'.1 ▸ z.2.1, z.2.2⟩, H.fresh, e'.2.1 ▸ H.books, H.credit⟩⟩
  obtain ⟨g1, g2, g3⟩ := R.game
  cases m with
  | ask m => by_cases hi : target m ∈ V.1; exacts [step_inside R hT hi, step_holder R hi]
  | deal extra =>
    have im : update (images a (keyOf V key.shown)) V (image a.2 (nearest (key.piece V))) = images a (keyOf V key) := funext fun U => by
      by_cases h : U = V
      · subst h; exact update_self ..
      · rw [update_of_ne h, images, images]; exact congrArg (fun x => image a.2 (nearest x)) (update_of_ne h ..)
    have sum : image a.2 (nearest (key.piece V)) + (∑ U with U ≠ V, images a (keyOf V key.shown) U + extra) = ∑ U, images a (keyOf V key) U + extra := by
      rw [← add_assoc, ← add_sum_erase _ _ (mem_univ V), filter_ne', sum_congr rfl fun U hU => show images a (keyOf V key.shown) U = images a (keyOf V key) U by
        rw [← im, update_of_ne (ne_of_mem_erase hU)]]; rfl
    simp only [Step, whole, both, layer, answer, down, serve_map, serve_call, beside, RimeEarned.AnySet.party, RimeEarned.AnySet.turned, RimeEarned.AnySet.step,
      Any.answer, Option.elim_none, map_pure, via_pure, RimeEarned.AnySet.after, R.low.1, g1]
    rcases hk : s.key with _ | k
    · simp only [Option.isSome_none, Bool.false_eq_true, if_false, Option.map_some, im, sum]
      exact .pure ⟨rfl, by have := same (k := some (∑ U, images a (keyOf V key) U + extra)) (f := s.fallen) (t' := { t with key := _ }) ⟨rfl, R.low.2⟩ ⟨rfl, rfl, rfl⟩
                           rwa [← g2, ← g3] at this ⊢⟩
    · simp only [Option.isSome_some, if_true, Option.map_none]
      refine .pure ⟨rfl, ?_⟩
      show Rel s { d with game := { d.game with key := some k } } t p
      rw [← hk, ← g1]; exact R
  | name gid =>
    simp only [Step, whole, both, layer, answer, down, serve_seq, serve_call, beside, RimeEarned.AnySet.party, RimeEarned.AnySet.turned, RimeEarned.AnySet.step,
      Any.answer, Option.elim_none, map_pure, via_pure, pure_bind, serve_pure, RimeEarned.AnySet.after, R.low.1, R.low.2, g1, g2]
    by_cases h : s.key.isSome ∧ s.gid = none <;> simp only [h, if_true, if_false, and_self]
    · refine .pure ⟨trivial, ?_⟩
      have := same (k := s.key) (g := some gid) (f := s.fallen) (t' := { t with key := s.key, gid := some gid }) ⟨rfl, rfl⟩ ⟨rfl, rfl, rfl⟩
      simpa only [g3] using this
    · exact .pure ⟨trivial, R⟩
  | corrupt l =>
    by_cases h : l ∈ V.1
    swap; · exact .lost (.inl fun c => h (c (mem_insert_self ..)))
    simp only [Step, whole, both, layer, answer, map_pure, via_pure, serve_pure, ← (agree h).store, (R.inside l h).1, g3]
    exact .pure ⟨rfl, by have := same (f := insert l s.fallen) R.low ⟨rfl, rfl, rfl⟩; rwa [← g1, ← g2] at this ⊢⟩
  | keyed c =>
    simp only [Step, whole, both, layer, answer, serve_map, routed, g3]
    by_cases h : Touches s.fallen c <;> simp only [h, if_true, if_false]
    swap; · exact .pure ⟨rfl, R⟩
    have f : s.fallen ⊆ V.1 := not_not.1 fun z => b (.inl z)
    have h' : Touches V.1 c := by cases c; exacts [f h, h.imp (f ·) (f ·), h.imp (f ·) (f ·)]
    simp only [via_map, Functor.map_map, Any.Code.keyed, via_call, split, if_pos h', outer]
    exact .same _ (leaves_all (P := fun _ => True) (fun _ => trivial) _) fun _ _ _ _ => .inr ⟨rfl, R⟩
omit R

/-- Falls and copies are not undone. -/
theorem answer_grows {key : Key G} (m : Move G) (s : State G) :
    Leaves (fun r => s.fallen ⊆ r.2.fallen ∧ ∀ l, (s.seats l).purse.copies ≤ (r.2.seats l).purse.copies) (answer pr D late a key checks m s) := by
  cases m with
  | ask m =>
    refine leaves_map (leaves_mono (leaves_logged _ (party_keeps (Good := fun _ => True) m trivial _ (fun _ _ => trivial) _) _) fun r k => ⟨Subset.refl _, fun l => ?_⟩)
    by_cases e : l = target m
    · subst e; simpa only [update_self] using k.2.le
    · simp only [update_of_ne e, le_refl]
  | deal => rw [answer]; split_ifs <;> exact ⟨Subset.refl _, fun _ => le_rfl⟩
  | name => rw [answer]; split_ifs <;> exact ⟨Subset.refl _, fun _ => le_rfl⟩
  | corrupt l => exact ⟨subset_insert _ _, fun _ => le_rfl⟩
  | keyed c => rw [answer]; split_ifs; exacts [leaves_map (leaves_all (fun _ => ⟨Subset.refl _, fun _ => le_rfl⟩) _), ⟨Subset.refl _, fun _ => le_rfl⟩]
variable (D a) in
def endA (new : Forgery → State G → Prop) (r : Forgery × State G) : Any.Code D Prop :=
  r.2.key.elim (pure False) fun t => forged (Any.Code.hash D) (.of a t) r.1 fun _ _ => new r.1 r.2
variable (D late a key checks) in
def endS (r : Forgery × Low G V) : Any.Code (drawsAt D V) Prop :=
  r.2.1.key.elim (pure False) fun t => (((¬ late → key.Passes checks) ∧ (∀ i, (r.2.1.books i).att ≤ G.ρ.Qa) ∧ r.2.2.copies ≤ 0) ∧ ·) <$>
    forged (Any.Code.hash _) (.of a t) r.1 fun _ input => if Win.approval = .approval then r.1.1 ∉ r.2.1.approved else ¬ Any.Released r.2.1.flags input
/-- The set V serves. -/
def Serves (late : Bool) (key : Key G) (checks : Checks G) (V : PieceSet G) (o : Forgery) (s : State G) : Prop :=
  (∀ i, i ∈ s.down ∨ o.1 ∈ (s.seats i).state.approved → i ∈ V.1) ∧ (¬ late → ∀ i ∉ s.down, ∀ S : Signers G, i ∈ S.1 → G.check (key.rest i S) (checks i))
theorem mem_down : i ∈ s.down ↔ i ∈ s.fallen ∨ G.ρ.Qa < ((s.seats i).state.books i).att ∨ 0 < (s.seats i).purse.copies := by
  simp only [State.down, mem_filter, mem_univ, true_and]
theorem run_le (hT : G.ρ.T ≤ G.N) (C₀ : Finset (Party G)) (q : Prog (Move G) (Move.Reply D) Forgery) (x₀ : Trace G) :
    worth (lawOf D) (q.serve (answer pr D late a (keyOf V key) checks) (start C₀) >>= endA D a (Serves late (keyOf V key) checks V)) (fun _ => none) ≤
      worth (lawOf (drawsAt D V)) ((aside Keyed.law (Prod.fst <$> q.serve (layer pr D late a (keyOf V key.shown) checks V o) ⟨start C₀, fun _ => [], 0, fun _ => x₀⟩)).serve
        (RimeEarned.AnySet.party pr (drawsAt D V) late a key checks) RimeEarned.AnySet.start >>= endS D late a key checks) fun _ => none := by
  rw [worth_split (V := V), aside_serve, worth_aside (lawOf _) Keyed.law (lawB D V) (fun _ => rfl) fun _ => rfl, serve_map, serve_serve_pair, via_bind, via_serve,
    bind_map_left, bind_map_left]
  refine serve_follows (hA := whole pr D V late a key checks) (hB := both pr D V late a key checks o) (Rel := fun s v _ => Rel s v.1 v.2.1 v.2.2) (Bad := Bad V)
    (fun m s b => leaves_via (leaves_mono (answer_grows m s) fun r h => b.imp (mt h.1.trans) fun ⟨l, c, z⟩ => ⟨l, c, z.trans_le (h.2 l)⟩))
    (fun m s v T R b => step_all R hT b m) (fun o s b => leaves_via ?_) (fun o s v T R => Prog.Below.worth ?_ _ _) q ?_
  · rw [endA]
    cases s.key with
    | none => exact id
    | some t =>
      rw [Option.elim_some]
      exact dead_forged (new := fun _ _ => Serves late (keyOf V key) checks V o s) _ _ _ fun _ _ c => b.elim (fun z => z fun l hl => c.1 l (.inl (mem_down.2 (.inl hl))))
        fun ⟨l, hl, z⟩ => hl (c.1 l (.inl (mem_down.2 (.inr (.inr z)))))
  · simp only [endA, endS, R.low.1]
    cases s.key with
    | none => exact .refl _
    | some t =>
      simp only [Option.elim_some, via_map, via_forged]
      refine below_forged _ _ _ fun _ _ c => ⟨⟨fun n l hl => c.2 n l fun z => hl (c.1 l (.inl z)), fun l => ?_, R.copies.le⟩, fun z => ?_⟩
      · by_cases hl : l ∈ V.1
        · exact (R.inside l hl).2.2.trans_le (Nat.zero_le _)
        · rw [(R.holds l hl).books]; exact not_lt.1 fun z => hl (c.1 l (.inl (mem_down.2 (.inr (.inl z)))))
      · obtain ⟨l, hl, z⟩ := R.approved _ z
        exact hl (c.1 l (.inr z))
  · exact ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl⟩, fun _ _ => ⟨rfl, nofun, rfl⟩, ⟨rfl, rfl⟩, fun _ _ => rfl, rfl, nofun,
      fun _ _ => ⟨rfl, rfl, .nil, nofun, fun _ _ => rfl, rfl, fun _ => rfl⟩⟩
end EarnedProperties.Sets
