import Refine.OgiveGame.Proof.Flags.Bodies
import Ogive.Proof.Pairs.KeepFlagsEnter
/-! # Flags -/
noncomputable section
namespace Refine.Ogive.Play
open Classical Common Function
open Common.Hop (eval eval_bind eval_pure eval_map eval_optionBind)
open Rust (le)
open Single
open _root_.Ogive (Hash Key Listed picks eval_orElse eval_need eval_test eval_up)
open _root_.Ogive.Pairs (groupOf taken tested filled)
namespace Flags
/-- The step of Flags on one list. -/
def step [Shake] (φ : Fns) (b : Bytes) (K : Keeper) (l : Listing) : Step (Keeper × Bytes) := do
  let x := K.pools[← K.pool l.pool]!
  let link ← must .refused x.link
  need (b.length = if l.last = .listed then 82 else 18) .malformed
  let n := num b 17 1
  need (num b 16 1 = l.done ∧ 1 ≤ n ∧ l.done + n ≤ l.attempts.length ∧ (0 < l.slots → n = l.attempts.length)) .refused
  let first ← if l.last = .listed then openChain φ K.s.g x link l (b.drop 18) else pure (l, [])
  let y := bodies φ K.s.g x link first.1 n
  pure ({ K with lists := K.lists ++ [{ y.1 with last := .tested }] }, first.2 ++ y.2)
theorem flags_eq [Shake] (φ : Fns) (K : Keeper) (b : Bytes) : K.flags φ b = K.onList b (step φ b) := rfl
theorem ok_bind {α β : Type} (a : α) (k : α → Step β) : (Except.ok a >>= k) = k a := rfl
theorem error_bind {α β : Type} (w) (k : α → Step β) : (Except.error w >>= k) = .error w := rfl
/-- The request, read as the front reads it. -/
def Read (b : Bytes) (last : Last) (r : ℕ × ℕ × Option (Fin 2 → Key)) : Prop :=
  r.1 < 2 ^ 8 ∧ r.2.1 < 2 ^ 8 ∧ (r.2.2.isSome ↔ last = .listed) ∧ b.drop 16 = le 1 r.1 ++ le 1 r.2.1 ++ r.2.2.elim [] joined
theorem Read.fields {b last r} (h : Read b last r) (l : 16 ≤ b.length) : num b 16 1 = r.1 ∧ num b 17 1 = r.2.1 ∧
    b.drop 18 = r.2.2.elim [] joined ∧ b.length = if last = .listed then 82 else 18 := by
  obtain ⟨a, c, o⟩ := r
  obtain ⟨h1, h2, h3, e⟩ := h
  obtain ⟨n1, e1⟩ := num_of_drop (n := 1) h1 (e.trans (List.append_assoc ..))
  obtain ⟨n2, e2⟩ := num_of_drop (n := 1) h2 e1
  refine ⟨n1, n2, e2, ?_⟩
  rw [length_of_drop e l]
  cases o
  · rw [if_neg fun k => by simpa using h3.2 k]; simp
  · rw [if_pos (h3.1 rfl)]; simp
theorem read_some {b : Bytes} {last} (h : b.length = if last = .listed then 82 else 18) : ∃ r, Read b last r := by
  have l : 18 ≤ b.length := by split at h <;> omega
  have e : b.drop 16 = le 1 (num b 16 1) ++ le 1 (num b 17 1) ++ b.drop 18 := by
    rw [drop_split (n := 1) (by omega), drop_split (a := 17) (n := 1) (by omega), List.append_assoc]
  split at h
  · obtain ⟨coin, ec⟩ := joined_surj (m := 2) (n := 256) (k := 32) (b := b.drop 18) rfl (by rw [List.length_drop, h])
    exact ⟨(_, _, some coin), num_lt b 16 1, num_lt b 17 1, by simpa, e.trans (by rw [← ec]; rfl)⟩
  · exact ⟨(_, _, none), num_lt b 16 1, num_lt b 17 1, by simpa, e.trans (by rw [List.drop_of_length_le (l := b) (i := 18) (by omega)]; rfl)⟩
variable {slots : Bool} {Y : Pairs.Setup slots} {W : World Y} {i : Y.Party} {K : Keeper} {k : Kept Y} {l : Listing} {b : Bytes}
set_option maxRecDepth 4000 in
/-- What the text and the model make of a request that is read. -/
theorem step_is [S : Shake] (hS : S = shake W.g) {φ : Fns} {n : ℕ} (R : Reads φ n W.g) (H : Holds W i K k) (T : Tidy K) {rest}
    (perm : K.lists.Perm (l :: rest)) {q} (hq : K.pool l.pool = .ok q) (link : K.pools[q]!.link.isSome) {r} (hr : Read b l.last r)
    (len : 16 ≤ b.length) : let left := { K with lists := rest }
    let z := eval W.g (Ogive.Pairs.flags W.a.2 W.t W.s k (hashOf l.d1) r.1 r.2.1 r.2.2)
    match z.1 with
    | none => (∃ w, step φ b left l = .error w) ∧ Holds W i left z.2
    | some (head, out) => let coin := r.2.2.elim l.coin joined
      let s := (eval W.g (picks W.a.2 W.t (hashOf l.d1) (⟨0, l.mu, (l.attempts.map bareA).map (⟨0, 0, 0, ·.w, 0⟩), ()⟩ : Listed Unit)
        ((anyOf (joined · = coin)).getD 0) l.done r.2.1)).length
      ∃ l' y, step φ b left l = .ok ({ left with lists := rest ++ [l'] }, y) ∧ l'.id = l.id ∧
        bareL l' = { bareL l with last := .tested, coin := coin, done := l.done + r.2.1 } ∧ (0 < l.slots → l'.chain.places.length = s) ∧
        (l.slots = 0 ∨ n = s → y = head.elim [] (fun h => bits h.1 ++ bits h.2) ++ bodyBytes s l.slots out ∧
          Holds W i { left with lists := rest ++ [l'] } z.2) := by
  intro left z
  have mem : l ∈ K.lists := perm.symm.subset List.mem_cons_self
  obtain ⟨d, L, P, hd, id, hL, has, mu, mul, few, att, sets, w, slot, stage, more⟩ := H.lists l mem
  have hP := has.at T.pools hq
  obtain ⟨v, hv⟩ : ∃ v, P.more.string = some v := by
    rw [hP.more.2.2.2.1, Option.isSome_map] at link; exact Option.isSome_iff_exists.1 link
  have lk : K.pools[q]!.link = some (bits (eval W.g (taken L.pid P.S P.p v))) := by rw [hP.more.2.2.2.1, hv]; rfl
  obtain ⟨f1, f2, f3, f4⟩ := hr.fields len
  obtain ⟨start, m, told⟩ := r
  have le8 : l.slots ≤ 8 := by cases slots <;> simp only [_root_.Ogive.Form.Slots] at slot <;> omega
  have pos : 0 < l.slots ↔ slots = true := by cases slots <;> simp only [_root_.Ogive.Form.Slots] at slot <;> simp <;> omega
  have done : l.done = L.more.chain.elim 0 (·.done) := by
    rcases e : L.more.chain with _ | c <;> rw [e] at more
    exacts [more.2.1, more.2.2.2.1]
  have old := (T.base.lists l mem).chain
  have drop (o) : Holds W i left (k.setList d o) := H.setList T perm id o
  generalize hlk : bits (eval W.g (taken L.pid P.S P.p v)) = lnk at lk
  obtain ⟨first, hfirst⟩ : ∃ first, first = if l.last = .listed then openChain φ (Y.group W.a W.t) K.pools[q]! lnk l (told.elim [] joined)
    else pure (l, []) := ⟨_, rfl⟩
  have text : step φ b left l = if start = l.done ∧ 1 ≤ m ∧ l.done + m ≤ L.places.length ∧ (slots = true → m = L.places.length) then
      first >>= fun first => let y := bodies φ (Y.group W.a W.t) K.pools[q]! lnk first.1 m
        pure ({ left with lists := rest ++ [{ y.1 with last := .tested }] }, first.2 ++ y.2) else .error .refused := by
    dsimp only at f1 f2 f3
    rw [step, show left.pool l.pool = .ok q from hq, hfirst]
    simp only [bind, Except.bind, show left.pools = K.pools from rfl, show left.s.g = _ from H.signer.1, lk, must, need, if_pos f4, f1, f2, f3,
      pos, att.length_eq]
    split_ifs <;> rfl
  have hv' : P.more.string.getD 0 = v := by rw [hv]; rfl
  have enter : (eval W.g (Ogive.Pairs.enter L.pid P.S P.p v d L.more.chain told).run = none ∧ ∃ w, first = .error w) ∨
      ∃ head c ch far, eval W.g (Ogive.Pairs.enter L.pid P.S P.p v d L.more.chain told).run = some (head, c) ∧
        let l₁ := { l with coin := told.elim l.coin joined, opened := bits c.d, chain := ⟨ch, far, l.chain.places⟩ }
        first = .ok (l₁, head.elim [] fun h => bits h.1 ++ bits h.2) ∧ Started W L.pid P L.places l₁ c := by
    rcases e : L.more.chain with _ | c <;> rw [e] at more
    · obtain ⟨coin, rfl⟩ := Option.isSome_iff_exists.1 (hr.2.2.1.2 more.1)
      have := open_chain W R hP v hd coin
      rw [hlk, ← show first = openChain φ _ _ lnk l (joined coin) from hfirst.trans (if_pos more.1)] at this
      revert this
      rcases eval W.g (Ogive.Pairs.enter L.pid P.S P.p v d none (some coin)).run with _ | ⟨head, c⟩
      · exact fun h => .inl ⟨rfl, h⟩
      · rintro ⟨h1, -, h3, h4⟩
        exact .inr ⟨head, c, _, _, rfl, h4, congrArg joined h1.symm, rfl, rfl, rfl, fun j => by rw [h3, more.2.2]; exact .none⟩
    · obtain ⟨h1, h2, h3, -, h5, h6, h7⟩ := more
      obtain rfl : told = none := Option.not_isSome_iff_eq_none.1 fun o => by have := hr.2.2.1.1 o; rw [h1] at this; cases this
      refine .inr ⟨none, c, l.chain.ch, l.chain.far, rfl, ?_, h2, rfl, h5, h6, h7⟩
      rw [hfirst, if_neg (by rw [h1]; nofun), ← h3]; rfl
  have hz : z = eval W.g (Ogive.Pairs.flags W.a.2 W.t W.s k d start m told) := by simp only [z, hd, hashOf_bits]
  have none' (h : Ogive.Pairs.Sym.InTurn slots L L.more.chain start m →
      eval W.g (Ogive.Pairs.enter L.pid P.S P.p v d L.more.chain told).run = none) : z = (none, k.setList d none) :=
    hz.trans (Ogive.Pairs.Sym.eval_flags_none fun L' P' e e' t => by
      obtain rfl := Option.some.inj (hL.symm.trans e); obtain rfl := Option.some.inj (has.1.symm.trans e'); exact hv' ▸ h t)
  by_cases t : start = l.done ∧ 1 ≤ m ∧ l.done + m ≤ L.places.length ∧ (slots = true → m = L.places.length)
  swap
  · rw [none' fun u => absurd ⟨u.1.trans done.symm, u.2.1, by have := u.1; have := u.2.2.1; omega, u.2.2.2⟩ t, text, if_neg t]
    exact ⟨⟨_, rfl⟩, drop _⟩
  rw [if_pos t] at text
  rcases enter with ⟨e, w', rfl⟩ | ⟨head, c, ch, far, e, rfl, st⟩
  · rw [none' fun _ => e, text]; exact ⟨⟨_, rfl⟩, drop _⟩
  obtain ⟨rfl, t2, t3, t4⟩ := t
  rw [hz, Ogive.Pairs.Sym.eval_flags_some hL has.1 ⟨done, t2, t3, t4⟩ (hv' ▸ e) rfl rfl rfl, hv', ← w]
  subst hlk
  obtain ⟨count, all⟩ := bodies_is hS R hP hv (L := L)
    (l := { l with coin := told.elim l.coin joined, opened := bits c.d, chain := ⟨ch, far, l.chain.places⟩ }) att sets hd mu le8 t3 few old st
  have co : (anyOf (joined · = told.elim l.coin joined)).getD 0 = c.coin := by rw [show told.elim l.coin joined = _ from st.coin, anyOf_joined]
  have num : (eval W.g (picks W.a.2 W.t (hashOf l.d1) (⟨0, l.mu, (l.attempts.map bareA).map (⟨0, 0, 0, ·.w, 0⟩), ()⟩ : Listed Unit)
      ((anyOf (joined · = told.elim l.coin joined)).getD 0) l.done m)).length = (eval W.g (picks W.a.2 W.t d L c.coin l.done m)).length := by
    have := congrArg List.length (found_places W.t (g := W.g) (d := d) (coin := c.coin) mu (same_sums att) W.a.2 l.done m)
    rw [List.length_map, List.length_map] at this
    rw [co, hd, hashOf_bits, List.map_map]; exact this
  dsimp only
  rw [num]
  refine ⟨_, _, text, rfl, ?_, fun p => ?_, fun p => ?_⟩
  · simp only [bareL, bodies]
  · have : l.chain.places = [] := List.eq_nil_iff_forall_not_mem.2 fun y my => by
      have := old y my; have := t4 (pos.1 p); omega
    exact count.trans (by rw [this]; exact Nat.zero_add _)
  · obtain ⟨by', st', co'⟩ := all p
    refine ⟨congrArg _ by', (drop _).snocList ⟨d, _, P, hd, id, update_self .., has.same rfl rfl, mu, mul, few,
      att.imp fun _ _ h => h.same rfl rfl, sets, w, slot, stage, rfl, st'.coin, st'.opened, rfl, st'.ch, st'.far, st'.kept⟩⟩
end Flags
theorem Pairs.same_flags (b : Bytes) : Pairs.Same (.flags b) := fun slots Y K g a x fit drawn s n σ i R hi _ => by
  have H := R.holds i hi
  letI S := shake g
  simp only [shared, Pairs.after, R.notes i]
  rcases onList_bare (s.keepers i) b with ⟨w, e, e'⟩ | ⟨l, rest, len, perm, sub, id, -, e, e'⟩
  · rw [e', onPass_error, ev_pure]
    have run : Request.run (K.φ g) (s.keepers i) (.flags b) = (none, s.keepers i) := by simp only [Request.run, Flags.flags_eq, e]; rfl
    exact ⟨(congrArg Prod.fst run).symm, R.still (.flags b) (R.used rfl _) (by rw [run]) (by rw [run]; exact H)⟩
  have refuse (h : ∀ m, ∃ w, Flags.step (K.φ g m) b { s.keepers i with lists := rest } l = .error w) :
      Request.run (K.φ g) (s.keepers i) (.flags b) = (none, { s.keepers i with lists := rest }) := by
    rw [Request.run]
    generalize Option.elim _ 0 _ = m
    obtain ⟨w, h⟩ := h m
    rw [Flags.flags_eq, e, h]; rfl
  have still (h : ∀ m, ∃ w, Flags.step (K.φ g m) b { s.keepers i with lists := rest } l = .error w) :=
    R.still (i := i) (.flags b) (N := bare { s.keepers i with lists := rest }) (R.used (i := i) (r := .flags b) rfl
      (Request.run (K.φ g) (s.keepers i) (.flags b)).1.isSome) (by rw [refuse h]) (by
        rw [refuse h]; exact H.sub (fun _ m => m) (fun _ m => m) sub.subset)
  obtain ⟨_, _, _, -, -, -, has, -⟩ := H.lists l (perm.symm.subset List.mem_cons_self)
  obtain ⟨q, hq⟩ := has.found
  have hq' : (bare { s.keepers i with lists := rest }).pool (bareL l).pool = .ok q := (bare_pool ..).trans hq
  rw [e', hq']
  simp only [Flags.ok_bind, bare_at, need]
  have lk : (bareP ({ s.keepers i with lists := rest } : Keeper).pools[q]!).link.isSome = (s.keepers i).pools[q]!.link.isSome := Option.isSome_map
  by_cases link : (s.keepers i).pools[q]!.link.isSome
  swap
  · have h (m) : ∃ w, Flags.step (K.φ g m) b { s.keepers i with lists := rest } l = .error w := ⟨.refused, by
      rw [Flags.step, show Keeper.pool { s.keepers i with lists := rest } l.pool = .ok q from hq]
      simp only [bind, Except.bind, Option.not_isSome_iff_eq_none.1 link, must]⟩
    rw [lk, if_neg link, Flags.error_bind, unless_error, onPass_error, ev_pure]
    exact ⟨(congrArg Prod.fst (refuse h)).symm, still h⟩
  rw [lk, if_pos link, Flags.ok_bind]
  rcases hr : anyOf (Flags.Read b l.last) with _ | r
  · have h (m) : ∃ w, Flags.step (K.φ g m) b { s.keepers i with lists := rest } l = .error w := ⟨.malformed, by
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 link
      rw [Flags.step, show Keeper.pool { s.keepers i with lists := rest } l.pool = .ok q from hq]
      simp only [bind, Except.bind, hv, must, need, if_neg fun c => let ⟨r, h⟩ := Flags.read_some c; anyOf_none.1 hr r h]⟩
    erw [hr]
    exact ⟨(congrArg Prod.fst (refuse h)).symm, still h⟩
  erw [hr]
  simp only [must, Flags.ok_bind, pure, Except.pure, unless_ok, onPass_ok]
  obtain ⟨all, key, ht⟩ := R.keyed hq
  have step (m) := Flags.step_is (W := R.world) rfl (K.reads g m drawn) H (R.tidy i) perm hq link (anyOf_spec hr) len
  obtain ⟨start, m, told⟩ := r
  have ev : eval g ((Pairs.move (.flags i (hashOf l.d1) start m told)).serve (Pairs.handler a x) σ) =
      let z := eval g (Ogive.Pairs.flags a.2 n.t (σ.key.getD 0) (σ.keepers i) (hashOf l.d1) start m told)
      (z.1, { σ with keepers := update σ.keepers i z.2 }) := by
    rw [Pairs.ev_move, Ogive.Pairs.answer, ht, show σ.key.getD 0 = all by rw [key]; rfl]
    conv_lhs => rw [key, Option.elim]
    exact Pairs.ev_at ..
  dsimp only at step ev
  generalize eval g (Ogive.Pairs.flags ..) = z at step ev
  obtain ⟨_ | ⟨head, out⟩, k'⟩ := z
  · have h (m) := (step m).1
    erw [ev_onReply_none g _ _ _ ev]
    exact ⟨(congrArg Prod.fst (refuse h)).symm, R.at (.flags b) (R.used rfl _) (by rw [refuse h]) (by rw [refuse h]; exact (step 0).2)⟩
  obtain ⟨l₀, y₀, e₀, id₀, -, c₀, -⟩ := step 0
  have seen : ((s.keepers i).flags (K.φ g 0) b).1.listOf b = some l₀ := by
    rw [Flags.flags_eq, e, e₀, unless_ok, Keeper.listOf, takeOut, List.find?_append,
      List.find?_eq_none.2 fun u hu => by simpa [← id] using (R.tidy i).apart perm u hu]
    simp [id₀, id]
  obtain ⟨l', y, e₁, -, nb, -, all'⟩ := step l₀.chain.places.length
  have run : Request.run (K.φ g) (s.keepers i) (.flags b) = (some y, { s.keepers i with lists := rest ++ [l'] }) := by
    rw [Request.run, seen, Option.elim, Flags.flags_eq, e, e₁]; rfl
  obtain ⟨rfl, holds⟩ := all' ((Nat.eq_zero_or_pos l.slots).imp_right c₀)
  erw [ev_onReply_some g _ _ _ ev]
  simp only [ev_bind, ev_found g (Pairs.answers a x), ev_pure, List.length_map]
  exact ⟨(congrArg Prod.fst run).symm, R.at (.flags b) (R.used rfl _) (by rw [run]; simp only [bare, List.map_append, List.map_singleton, nb]; rfl)
    (by rw [run]; exact holds)⟩
end Refine.Ogive.Play
