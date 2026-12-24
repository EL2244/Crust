import Refine.FrazilRobust.Proof.Rules.Log
/-! # One use along all parts -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Fits
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open frazil.key (Group Share)
open frazil.sources (Want Expanded)
open frazil_robust.holder (Holder)
open seed_engine (Abort)
open Common (Bytes Vec)
open Refine.Mldsa (read Gives)
open Refine.SeedEngine.Large (P)
open Refine.Frazil.Proof.Lists (mem_rising rising_sorted rising_nodup umax shl_one grown push_at deref_mut_spec mapM_take nats_at copy_eq
  try_inj bind_some pure_some pure_ok)
open Refine.Frazil.Shelf (index_eq index_eq' index_mut_eq index_mut_eq' slice_index_eq vec_ext bytes_eq ident_inj)
set_option linter.unusedSectionVars false

open frazil_robust.ahead (Ahead)
variable {aes : Cipher} {M N : Memory} {log : List Event} {seen : List Bytes}

theorem Inv.more (h : Inv M seen log) (L : List Bytes) : Inv M (L ++ seen) log := by
  simpa using h.move (E := []) (seen' := L ++ seen) h.loose (fun y a q => List.mem_append_right _ (h.names y a q)) (fun _ => List.mem_append_right _)
    (fun y _ _ => ⟨.refl _ y, fun _ => id⟩) (fun _ _ => id) h.coins (by simp) (by simpa using h.fine) (by simpa using h.each) (by simp) fun _ a b => stay a b
theorem Inv.began (h : Inv M seen log) (e : Began M N) : ∃ o, N.lists = M.lists ++ [o] ∧ N.begun = M.begun + 1 ∧ Inv N seen (log ++ [.listed o.coin o.positions]) := by
  have l := (e.loose h.loose).1
  obtain ⟨A, i, o, -, -, -, s, c, f, b, fc, -, -, free, -, rfl⟩ := e
  obtain ⟨a1, -, a3, a4, -⟩ := listedOn_facts h.loose.nodup b c f free
  simp only [Prod.mk.injEq] at s
  have k : Inv { M with word := none, begun := M.begun + 1, shelf := listedOn M.shelf i o.coin o.positions } seen log :=
    h.quiet (l.sub (List.sublist_append_left ..)) a1.1 a3 (fun _ => id) (.refl _) h.each fun _ a b => stay a b
  have new (L) : Event.listed o.coin L ∉ log := fun q => (h.listed _ _ q).1.2.2 fc
  refine ⟨o, rfl, rfl, l, k.names, h.fine.snoc (fun early c L late q x hx y hy z => ?_) new, ?_, fun z hz => ?_, fun c L q => ?_,
    fun x q => k.masked x (by simpa using q), fun early c L late q y hy => ?_⟩
  · refine (h.locked early c L late q y hy).resolve_right ?_
    rintro (⟨w, a, b, -, rfl⟩ | a)
    · obtain ⟨u, v⟩ := Owns.listed ((h.loose.lists.2 w a).2 b).2 (List.fst_mem_of_mem_zipIdx hy)
      rcases z with z | z <;> simp [← z, free x hx] at u v
    · rcases z with z | z <;> simp [Gone, ← z, free x hx] at a
  · rw [List.map_append, List.nodup_append]
    exact ⟨h.coins, List.nodup_singleton _, fun c hc d hd z => by
      obtain ⟨w, a, rfl⟩ := List.mem_map.1 hc
      have z : w.coin = o.coin := z.trans (List.mem_singleton.1 hd)
      exact new w.positions (z ▸ (h.each w a).1)⟩
  · rcases List.mem_append.1 hz with q | q
    · have := h.each z q
      exact ⟨List.mem_append_left _ this.1, by simpa using this.2.1, by simpa using this.2.2⟩
    · cases List.mem_singleton.1 q
      refine ⟨by simp, fun i => ?_, by simp [(Lists.counts_nil s.2.2.2.2).1]⟩
      simpa [s.2.2.2.1] using fun q => have ⟨L, q⟩ := h.fine.listed q; new L q
  · rcases List.mem_append.1 q with q | q
    · exact k.listed c L q
    · cases List.mem_singleton.1 q
      obtain ⟨w, ew, -⟩ := id fc
      refine ⟨⟨c, h.names _ c (.inl fc), a4⟩, f, fun y hy => ?_⟩
      obtain ⟨u, v⟩ := free y hy
      have su := h.names _ (f y hy).1 (.inr (.inr (by simp [u])))
      have sv := h.names _ (f y hy).2 (.inr (.inl (by simp [v])))
      rw [attemptMark_eq] at u
      rw [kitMark_eq] at v
      refine ⟨su, sv,
        fun B eB ⟨r, O, run⟩ z => ?_⟩
      have st := (h.loose.work B eB).stage
      dsimp only at st
      rw [run] at st
      obtain ⟨w, ew, u⟩ := Option.bind_eq_some_iff.1 u
      obtain ⟨_, ea, -⟩ := Option.map_eq_some_iff.1 u
      cases st.2.2.2.1 w (z ▸ ew) _ (Frazil.Proof.Lists.join_some ea).2
  · rcases List.eq_nil_or_concat late with rfl | ⟨late, z, rfl⟩
    · obtain ⟨-, ⟨⟩⟩ := List.append_inj' q rfl
      exact .inr (.inl ⟨o, by simp, by simp [s.1], rfl, rfl⟩)
    · rw [List.concat_eq_append, ← List.cons_append, ← List.append_assoc] at q
      exact (k.locked early c L late (List.append_inj' q rfl).1 y hy).imp (fun ⟨i, a, b⟩ => ⟨i, a, by simp [b]⟩)
        (.imp (fun ⟨w, a, b⟩ => ⟨w, List.mem_append_left _ a, b⟩) id)

variable [X : Ext]
theorem Inv.step (h : Inv M seen log) {i o c reply y} (e : M.lists[i]? = some o) (ho : ¬ o.held) (s : o.step aes M.holder M.shelf c reply = some (.ok y)) :
    Inv { M with lists := M.lists.set i y.2.1, shelf := y.2.2 } seen (log ++ (((o.positions.take y.2.1.tale.masked).drop o.tale.masked).map (.masked ·.2) ++
      (List.range' o.bodies.length (y.2.1.bodies.length - o.bodies.length)).map (.released o.coin))) := by
  have m := List.mem_of_getElem? e
  obtain ⟨l, fit, fades⟩ := h.loose.step e ho s
  obtain ⟨⟨-, f⟩, q⟩ := h.loose.lists.2 o m
  obtain ⟨old, own⟩ := q ho
  obtain ⟨k1, k2, -, k4, k5, k3, k6⟩ := Lists.keeps aes _ _ o c reply y old ho s
  simp only [Prod.mk.injEq] at k1
  have m' : y.2.1 ∈ M.lists.set i y.2.1 := List.mem_of_getElem? (List.getElem?_set_self (List.getElem?_eq_some_iff.1 e).1)
  have own' := ((l.lists.2 _ m').2 k6).2
  have p0 := (old.work ho).2.2.1
  have p1 := (fit.work k6).2.2.1
  have le := k4.length_le
  have lp := old.tale.1.seats.1.trans old.seats.1.le
  obtain ⟨e1, e2, e3⟩ := h.each o m
  have thin : Thins M.shelf y.2.2 := k3 ▸ (marked_facts _ (fun x hx => f x (List.mem_of_mem_drop (List.mem_of_mem_take hx))) M.shelf).1
  have fresh {x} (hx : x ∈ (o.positions.take y.2.1.tale.masked).drop o.tale.masked) : x ∈ o.positions ∧ M.shelf.kitMark x.2 = some .Listed ∧
      y.2.2.kitMark x.2 = some .Masked := by
    obtain ⟨j, ej⟩ := List.getElem?_of_mem hx
    rw [List.getElem?_drop, List.getElem?_take] at ej
    split at ej
    · exact ⟨List.mem_of_getElem? ej, by simpa [show ¬ o.tale.masked + j < o.picks.length by omega] using (own.2.2 _ (List.mk_mem_zipIdx_iff_getElem?.2 ej)).2,
        (own'.2.2 _ (List.mk_mem_zipIdx_iff_getElem?.2 (k1.2.1 ▸ ej))).2.trans (by rw [if_pos (by dsimp only; omega)])⟩
    · cases ej
  have nd : (((o.positions.take y.2.1.tale.masked).drop o.tale.masked).map (·.2)).Nodup :=
    own.2.1.sublist (((List.drop_sublist ..).trans (List.take_sublist ..)).map _)
  have parts : o.positions.take y.2.1.tale.masked = o.positions.take o.tale.masked ++ (o.positions.take y.2.1.tale.masked).drop o.tale.masked := by
    conv_lhs => rw [← List.take_append_drop o.tale.masked (o.positions.take _), List.take_take, Nat.min_eq_left (by omega)]
  generalize (o.positions.take y.2.1.tale.masked).drop o.tale.masked = F at *
  refine h.move l (fun z a q => h.names z a (alive_back (fades z a) q)) (fun _ => id) (fun z a _ => ⟨(fades z a).1, fun _ => (fades z a).2⟩) (fun _ _ => id)
    (by rw [coins_set e k1.1]; exact h.coins) (by simp) (h.fine.append ?_ fun z hz => ?_) (fun z hz => ?_) (fun k q => ?_) fun z hz q => ?_
  · refine List.nodup_append.2 ⟨?_, (List.nodup_range' ..).map fun _ _ z => by cases z; rfl, fun _ a _ b z => by
      obtain ⟨_, -, rfl⟩ := List.mem_map.1 a; obtain ⟨_, -, rfl⟩ := List.mem_map.1 b; cases z⟩
    simpa [Function.comp_def] using nd.map (f := Event.masked) fun _ _ z => by cases z; rfl
  · rcases List.mem_append.1 hz with q | q <;> obtain ⟨x, hx, rfl⟩ := List.mem_map.1 q
    · exact ⟨nofun, ⟨_, _, e1, List.mem_map_of_mem (fresh hx).1⟩, fun z => by simpa [(fresh hx).2.1] using h.masked _ z⟩
    · have := List.mem_range'_1.1 hx
      have lx : x < o.positions.length := by omega
      exact ⟨nofun, ⟨_, e1, _, List.getElem?_eq_getElem lx, e3 _ (List.mem_take_iff_getElem.2 ⟨x, by omega, rfl⟩)⟩, fun z => by have := (e2 x).1 z; omega⟩
  · rcases mem_set_cases hz with rfl | ⟨j, n, q⟩
    · refine ⟨by simp [k1.1, k1.2.1, e1], fun n => by simp [k1.1, e2]; omega, fun x hx => ?_⟩
      rw [k1.2.1, parts] at hx
      exact (List.mem_append.1 hx).elim (fun q => List.mem_append_left _ (e3 x q)) fun q => by simp only [List.mem_append, List.mem_map]; exact .inr (.inl ⟨x, q, rfl⟩)
    · obtain ⟨a, b, d⟩ := h.each z (List.mem_of_getElem? q)
      have : o.coin ≠ z.coin := fun c => n ((List.getElem?_inj (by simpa using (List.getElem?_eq_some_iff.1 q).1) h.coins).1 (by simp [q, e, c]))
      exact ⟨List.mem_append_left _ a, fun n => by simp [b, this], fun x hx => List.mem_append_left _ (d x hx)⟩
  · obtain ⟨x, hx, rfl⟩ : ∃ x ∈ F, x.2 = k := by simpa using q
    exact (fresh hx).2.2
  · obtain ⟨j, ej⟩ := List.getElem?_of_mem hz
    by_cases n : j = i
    · cases (n ▸ ej).symm.trans e
      exact .inl ⟨_, m', k6, k1.1, k1.2.1⟩
    · exact stay (mem_set_of ej n) q
theorem Inv.stepped (hX : Sound aes) (h : Inv M seen log) {A v r t} (e : M.work = some A) (s : (stepped aes v).run ⟨A, M.holder, M.shelf⟩ = .ok (r, t))
    (new : ∀ d ∈ wholes t.shelf, d ∈ seen → d ∈ wholes M.shelf) :
    Inv { M with work := some t.work, holder := t.holder, shelf := t.shelf } (wholes t.shelf ++ seen) log := by
  have f := h.loose.work A e
  obtain ⟨a, b⟩ := stepped_fit hX h.loose.holder.1 f s
  obtain ⟨w, c, d⟩ := stepped_ends _ _ _ s
  obtain ⟨u, -, g, run⟩ := went_facts f c
  have still : Fades w.shelf t.shelf ∧ (Running t.work → t = w) := by
    have := still_ended w u
    rcases d with rfl | rfl | rfl
    exacts [⟨.refl _, fun _ => rfl⟩, ⟨this.2.1, (absurd · (ended_ended _))⟩, ⟨this.2.1.trans (still_ended _ (this.1.nodup u)).2.1, (absurd · (ended_ended _))⟩]
  simpa using h.move (E := []) (h.loose.bench a b (stepped_stays f s)) (fun y a q => List.mem_append_left _ (alive_whole a q)) (fun _ => List.mem_append_right _)
    (fun y hy q => by
      by_cases c : y.1.take 8 ∈ FrazilRobust.names M.shelf
      · exact ⟨(g y hy c).1.trans (still.1 y hy).1, fun off => (still.1 y hy).2 ∘ (g y hy c).2 fun z => off A e z.1 z.2⟩
      · have : t.shelf.held y.1 = none := by
          cases z : t.shelf.held y.1 with
          | none => rfl
          | some k => exact absurd (short_of (new _ (whole_mem hy z) q)) c
        simp [Wanes, attemptMark_eq, kitMark_eq, Shelf.FreeCoin, this])
    (fun d q off B eB r z => by
      cases eB
      cases still.2 r
      exact (run r).elim (fun x => off A e x.1 (x.2 ▸ z)) fun x => x.1 (short_of (new _ (went_whole c x.1 x.2) (z ▸ q))))
    h.coins (by simp) (by simpa using h.fine) (by simpa using h.each) (by simp) fun _ a b => stay a b

omit X in
theorem events_at {kind b i o o'} (c : N.begun = M.begun) (f : M.find b = some i) (e : M.lists[i]? = some o) (e' : N.lists[i]? = some o') :
    events M N (kind, b) = if kind = 9 then ((o.positions.take o'.tale.masked).drop o.tale.masked).map (.masked ·.2) ++
      (List.range' o.bodies.length (o'.bodies.length - o.bodies.length)).map (.released o.coin)
    else if kind ∈ [10, 13, 14] ∧ True' o (b.drop 10) then [.shown o.coin (byteIn b 10)] else [] := by
  simp only [events, c, f, e, e', True', byteIn, ne_eq, not_true, if_false, Option.toList_some, List.flatMap_singleton, List.zip_cons_cons, List.zip_nil_left,
    List.drop_drop, List.getD_eq_getElem?_getD, List.getElem?_drop]
omit X in
theorem events_calm {kind b} (c : N.begun = M.begun) (l : kind = 9 → Level M N) :
    events M N (kind, b) = [] ∨ kind ∈ [10, 13, 14] ∧ ∃ o ∈ M.lists, ∃ n < o.bodies.length, events M N (kind, b) = [.shown o.coin n] := by
  cases f : M.find b with
  | none => exact .inl (by simp [events, c, f])
  | some i =>
    obtain ⟨o, e⟩ := find_some f
    cases e' : N.lists[i]? with
    | none => exact .inl (by simp [events, c, f, e'])
    | some o' =>
      rw [events_at c f e e']
      split
      · exact .inl (by simp [l ‹_› i o o' e e'])
      split <;> rename_i q
      · obtain ⟨a, z, -⟩ := q.2
        exact .inr ⟨q.1, o, List.mem_of_getElem? e, _, by simpa [byteIn] using (List.getElem?_eq_some_iff.1 z).1, rfl⟩
      · exact .inl rfl
theorem Inv.did (hX : Sound aes) (h : Inv M seen log) {kind b} (d : Did aes M kind b N)
    (new : ∀ d ∈ wholes N.shelf, d ∈ seen → d ∈ wholes M.shelf) :
    Inv N (wholes N.shelf ++ seen) (log ++ events M N (kind, b)) := by
  cases d with
  | calm _ c l =>
    rcases events_calm (b := b) c.counts.1 l with e | ⟨-, o, m, n, q, e⟩ <;> rw [e]
    exacts [(List.append_nil log).symm ▸ (h.calm hX c).more _, ((h.shown m q).calm hX c).more _]
  | stepped A v r t k e s =>
    rw [(events_calm (by rfl) (by omega)).resolve_right (by simp [k]), List.append_nil]
    exact h.stepped hX e s new
  | began _ c =>
    obtain ⟨o, a, c, q⟩ := h.began c
    simpa [events, a, c] using q.more _
  | step i o c reply y k f e ho s =>
    rw [events_at (by rfl) f e (N := { M with lists := M.lists.set i y.2.1, shelf := y.2.2 }) (List.getElem?_set_self (List.getElem?_eq_some_iff.1 e).1), if_pos k]
    exact (h.step e ho s).more _
  | shown i o _ k f e t c s =>
    obtain ⟨o', e'⟩ := Option.isSome_iff_exists.1 s
    obtain ⟨a, z, -⟩ := id t
    rw [events_at (c.counts.1.trans (close_counts ..).1) f e e', if_neg (by rintro rfl; simp at k), if_pos ⟨k, t⟩]
    refine (((h.shown (List.mem_of_getElem? e) (by simpa [byteIn] using (List.getElem?_eq_some_iff.1 z).1)).close e _ fun n hn early l late q => ?_).calm hX c).more _
    obtain ⟨_, -, rfl⟩ := split_append (by simp) q
    cases hn
    exact ⟨_, Nat.lt_succ_self _, by simp⟩

theorem lived (hX : Sound aes) (h : Lived aes M seen log) (clean : .clash ∉ log) : Inv M seen log := by
  induction h with
  | new h hh =>
    exact ⟨⟨⟨hh, by simp [FitShelf]⟩, fun _ e => (nomatch e), ⟨by simp, fun _ e => nomatch e⟩, .nil⟩, fun _ a q => (nomatch alive_whole a q), .nil, .nil, fun _ e => (nomatch e),
      fun _ _ e => (nomatch e), fun _ e => (nomatch e), fun _ _ _ _ e => by simp at e⟩
  | @part M seen _ A a x y N _ e ih =>
    have new : ∀ d ∈ wholes N.shelf, d ∈ seen → d ∈ wholes M.shelf := by
      by_contra q
      exact clean (by rw [told, if_neg q]; simp)
    rw [told, if_pos new, List.append_nil] at clean ⊢
    have ih := ih fun q => clean (List.mem_append_left _ q)
    have : Inv (served { M with word := A } x.1) _ _ :=
      ⟨⟨ih.loose.holder, ih.loose.work, ih.loose.lists, ih.loose.apart⟩, ih.names, ih.fine, ih.coins, ih.each, ih.listed, ih.masked, ih.locked⟩
    exact this.did hX (takesPart_did a x _ _ _ e) new
  | @last M _ _ l A _ ih =>
    have ih := ih clean
    exact ⟨⟨ih.loose.holder, ih.loose.work, ih.loose.lists, ih.loose.apart⟩, ih.names, ih.fine, ih.coins, ih.each, ih.listed, ih.masked, ih.locked⟩
  | abandon _ ih => exact (ih clean).calm hX (.abandon _)
  | withdraw n _ ih => exact (ih clean).calm hX (calm_withdraw _ n).1
  | forget n _ ih => exact (ih clean).calm hX (calm_forget _ n)
  | discard _ ih => exact (ih clean).calm hX (.discard _)
theorem oneUse : OneUse := fun _ hX _ _ _ h clean => by
  have f := (lived hX h clean).fine
  refine ⟨f.nodup _ fun l e a n q z m u => ?_, f.nodup _ fun l e a n q z m u => ?_, f.nodup _ fun l e a n q z m u => ?_, fun before e after q => ?_⟩
  · cases e <;> cases q; cases z <;> cases u; exact n _ m
  · cases e <;> cases q; cases z <;> cases u; exact n m
  · cases e <;> cases q; cases z <;> cases u; exact n m
  · have := f.due q
    cases e <;> exact this

end Refine.FrazilRobust.Proof.Fits
