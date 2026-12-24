import Sylvanite.Spec.Tokens.Hosted
import Sylvanite.Proof.Impl.Tokens.Engine
import Sylvanite.Proof.Impl.Tokens.WholeCost
/-! `shim` behind the host is the MAC layer behind the keeper behind `front`. -/
open Aeneas Aeneas.Std sylvanite_tokens machine
namespace Sylvanite.Impl.Tok.Engine
open Final hiding Bytes
open Final.Model Sylvanite.Tok Sylvanite.Tok.Engine Sylvanite.Tok.Gate Sylvanite.Tok.Whole

variable {Q : Type} {R : Q → Type} {Leak ι : Type} {M : Model Q R} {l : Limits} {slack : ℕ} {own : ℕ → ι} {keys : Keys ι}
  {code : U8} {mac : Tok.Bytes → Tok.Bytes → Comp Q R Tok.Bytes} {short : Tok.Bytes → Comp Q R (Option Tok.Bytes)}
  {k : Kind}

/-- One object as the five layers see it. -/
structure One (l : Limits) (own : ℕ → ι) (keys : Keys ι) (latest : ℕ → ℕ) (g : Guest) (z : Note) (x : Bool × U64) (e : Seen)
    (s : Bool × Option Action) (i : ι) : Prop where
  user : e.user = g.user
  key : z.key = if x.1 then List.ofFn (keys i) else List.replicate 32 0
  mark : s.1 = x.1
  began : z.began = x.2 ∧ e.time = x.2.val ∧ e.time ≤ latest g.user
  live : ∀ a ∈ g.last, ¬ ended a → z.last = some a ∧ e.last = some a ∧ s.2 = some a ∧
    (l.start ≤ e.time ∧ e.time < l.start + l.windows * (86400 - l.skew)) ∧ (counts a → g.drawn = false → g.asked ≤ e.time + 3000) ∧
    z.drawn = g.drawn ∧ e.drawn = g.drawn

structure All (l : Limits) (own : ℕ → ι) (keys : Keys ι) (h : Host) (v : List Note) (f : Host) (p : List (Bool × U64))
    (κ : Keeper) (w : View ι) : Prop where
  same : f.objs = h.objs ∧ f.latest = h.latest
  count : κ.count = h.count
  clock : ∀ j, κ.clock j ≤ h.latest j
  len : v.length = h.objs.length ∧ p.length = h.objs.length ∧ κ.objs.length = h.objs.length ∧
    w.1.length = h.objs.length ∧ w.2.length = h.objs.length
  one : ∀ (n : ℕ) g z x e s i, h.objs[n]? = some g → v[n]? = some z → p[n]? = some x → κ.objs[n]? = some e →
    w.1[n]? = some s → w.2[n]? = some i → One l own keys h.latest g z x e s i

variable {h f : Host} {v p κ} {w : View ι}

theorem All.get (a : All l own keys h v f p κ w) {n : ℕ} {g} (e : h.objs[n]? = some g) : ∃ z x c s i, v[n]? = some z ∧
    p[n]? = some x ∧ κ.objs[n]? = some c ∧ w.1[n]? = some s ∧ w.2[n]? = some i ∧ One l own keys h.latest g z x c s i := by
  have lt := (List.getElem?_eq_some_iff.1 e).1
  obtain ⟨l1, l2, l3, l4, l5⟩ := a.len
  have e1 := List.getElem?_eq_getElem (l1 ▸ lt); have e2 := List.getElem?_eq_getElem (l2 ▸ lt)
  have e3 := List.getElem?_eq_getElem (l3 ▸ lt); have e4 := List.getElem?_eq_getElem (l4 ▸ lt)
  have e5 := List.getElem?_eq_getElem (l5 ▸ lt)
  exact ⟨_, _, _, _, _, e1, e2, e3, e4, e5, a.one n _ _ _ _ _ _ e e1 e2 e3 e4 e5⟩

/-- `l'` is `l` with entry `n` replaced by `x`. -/
def Put {α} (l l' : List α) (n : ℕ) (x : α) : Prop := l'.length = l.length ∧ l'[n]? = some x ∧ ∀ m, m ≠ n → l'[m]? = l[m]?

theorem Put.set {α} {l : List α} {n y} (e : l[n]? = some y) (x) : Put l (l.set n x) n x :=
  ⟨by simp, by simp [(List.getElem?_eq_some_iff.1 e).1], fun _ ne => List.getElem?_set_ne ne.symm⟩
theorem Put.modify {α} {l : List α} {n y} (e : l[n]? = some y) (g) : Put l (l.modify n g) n (g y) :=
  ⟨by simp, by simp [e], fun _ ne => List.getElem?_modify_ne _ _ ne.symm⟩
theorem Put.refl {α} {l : List α} {n y} (e : l[n]? = some y) : Put l l n y := ⟨rfl, e, fun _ _ => rfl⟩
theorem Put.trans {α} {l l' l'' : List α} {n x y} (a : Put l l' n x) (b : Put l' l'' n y) : Put l l'' n y :=
  ⟨b.1.trans a.1, b.2.1, fun m ne => (b.2.2 m ne).trans (a.2.2 m ne)⟩

theorem All.put (a : All l own keys h v f p κ w) {n j : ℕ} {act now dr c' v' p' κ' w1 z x e s i} (lt : n < h.objs.length)
    (hv : Put v v' n z) (hp : Put p p' n x) (hκ : Put κ.objs (Keeper.objs κ') n e) (hw : Put w.1 w1 n s) (hi : w.2[n]? = some i)
    (hc : κ'.count = c') (ck : ∀ u, κ'.clock u ≤ (h.saw n j act now dr).latest u)
    (o : One l own keys (h.saw n j act now dr).latest ⟨j, act, now, dr⟩ z x e s i) :
    All l own keys { h.saw n j act now dr with count := c' } v' (f.saw n j act now dr) p' κ' (w1, w.2) where
  same := by simp [Host.saw, a.same]
  count := hc
  clock := ck
  len := by simpa [Host.saw, hv.1, hp.1, hκ.1, hw.1] using a.len
  one m g z' x' e' s' i' e0 e1 e2 e3 e4 e5 := by
    by_cases c : m = n
    · subst c
      obtain rfl : _ = g := by simpa [Host.saw, lt] using e0
      cases hv.2.1.symm.trans e1; cases hp.2.1.symm.trans e2; cases hκ.2.1.symm.trans e3
      cases hw.2.1.symm.trans e4; cases hi.symm.trans e5
      exact o
    · have := a.one m g z' x' e' s' i' ((List.getElem?_set_ne (Ne.symm c)).symm.trans e0) (hv.2.2 m c ▸ e1) (hp.2.2 m c ▸ e2)
        (hκ.2.2 m c ▸ e3) (hw.2.2 m c ▸ e4) e5
      refine { this with began := ⟨this.began.1, this.began.2.1, this.began.2.2.trans ?_⟩ }
      simp only [Host.saw, Function.update_apply]; split <;> simp_all

theorem latest_le (h : Host) (n j a now d u) : h.latest u ≤ (h.saw n j a now d).latest u := by
  simp only [Host.saw, Function.update_apply]; split <;> simp_all

abbrev Tied (l : Limits) (own : ℕ → ι) (keys : Keys ι) {β} (o : (β × Host) × List Note)
    (o' : ((β × Host × List (Bool × U64)) × Keeper) × View ι) : Prop :=
  o.1.1 = o'.1.1.1 ∧ All l own keys o.1.2 o.2 o'.1.1.2.1 o'.1.1.2.2 o'.1.2 o'.2

theorem key_eq (cfg j) : bytesV (keyOf own keys cfg j).val = if cfg.sealed then List.ofFn (keys (own j)) else List.replicate 32 0 := by
  simp only [keyOf, Array.make_val, bytesV, List.map_ofFn, Function.comp_def]
  split
  · rfl
  · exact List.ofFn_const ..

/-- The keeper answers as the host does, and does not refuse. -/
theorem answer_stored (a : All l own keys h v f p κ w) (hs : 3000 + 2 * slack ≤ l.skew) {j act t tm d now} (ev ev' fault)
    (ty : Timely slack (h.latest j) t now d act) (c : counts act → d = false → t ≤ tm + 3000) (le : tm ≤ h.latest j) :
    ∃ κ', answer l false κ ⟨j, tm, some act, d⟩ ev' fault act =
        some ((stored (h.count j) ev' fault act).1, κ') ∧ κ'.objs = κ.objs ∧
      κ'.count = Function.update h.count j (stored (h.count j) ev fault act).2 ∧ ∀ u, κ'.clock u ≤ h.latest u := by
  have keep : κ.count = Function.update h.count j (h.count j) := by simp [a.count]
  cases act
  case Swap r old new =>
    simp only [answer, stored]
    split
    · exact ⟨_, rfl, rfl, keep, a.clock⟩
    rename_i e
    have e : counts (.Swap r old new) := by simp only [counts, decide_eq_true_eq]; exact not_not.1 e
    have := ty.1; have := ty.2 e; have := c e; have := a.clock j
    rw [if_neg (by cases d <;> simp_all; omega), a.count]
    refine ⟨_, rfl, rfl, by dsimp only; split <;> simp, fun u => ?_⟩
    dsimp only
    split
    · exact a.clock u
    · simp only [Function.update_apply]; split
      · subst u; exact max_le (a.clock _) le
      · exact a.clock u
  case Read r => exact ⟨_, by simp only [answer, stored, a.count], rfl, keep, a.clock⟩
  case Check => exact ⟨_, by simp [answer, stored], rfl, keep, a.clock⟩
  all_goals exact ⟨_, rfl, rfl, keep, a.clock⟩

theorem join_call (hs : 3000 + 2 * slack ≤ l.skew) (q : Timed) (a : All l own keys h v f p κ w) : Bis (Tied l own keys)
    (wrap (shim (M := M) (Leak := Leak) code (keyOf own keys) mac short k) (host l slack q h) v)
    (wrap (sealings mac own keys) (wrap (keeper l false) (front slack code mac short k q (f, p)) κ) w) := by
  obtain ⟨⟨cfg, j⟩ | ⟨n, op, field, origin, now⟩ | ⟨n, ev, fault⟩ | j | ⟨j, j'⟩, clock⟩ := q
  · simp only [host, front]
    rcases e : admitted code k cfg with _ | c
    · split
      · simp only [wrap_map, wrap_call, shim, e]; exact .pure ⟨rfl, a⟩
      · exact .pure ⟨rfl, a⟩
    obtain ⟨-, -, s1, s2⟩ := admitted_some e
    simp only [Option.elim, wrap_map, wrap_call, keeper, s2]
    split
    swap; · exact .pure ⟨rfl, a⟩
    simp only [wrap_map, wrap_call, shim, e, Option.elim, sealings, Shown.fill, UQ.put, pure_bind, Functor.map_map, map_bind,
      map_pure]
    refine .same _ fun b => .pure ⟨rfl, ?_⟩
    cases b
    · exact a
    obtain ⟨l1, l2, l3, l4, l5⟩ := a.len
    refine ⟨by simp [a.same], a.count, a.clock, by simp [View.note, Shown.note, *], ?_⟩
    intro m g z x e s i e0 e1 e2 e3 e4 e5
    simp only [View.note, Shown.note, if_true] at e0 e1 e2 e3 e4 e5
    by_cases lt : m < h.objs.length
    · rw [List.getElem?_append_left (by omega)] at e0 e1 e2 e3 e4 e5
      exact a.one m _ _ _ _ _ _ e0 e1 e2 e3 e4 e5
    · rw [List.getElem?_append_right (by omega)] at e0 e1 e2 e3 e4 e5
      obtain rfl := List.mem_singleton.1 (List.mem_of_getElem? e0); obtain rfl := List.mem_singleton.1 (List.mem_of_getElem? e1)
      obtain rfl := List.mem_singleton.1 (List.mem_of_getElem? e2); obtain rfl := List.mem_singleton.1 (List.mem_of_getElem? e3)
      obtain rfl := List.mem_singleton.1 (List.mem_of_getElem? e4); obtain rfl := List.mem_singleton.1 (List.mem_of_getElem? e5)
      exact ⟨rfl, key_eq .., s1, ⟨rfl, rfl, Nat.zero_le _⟩, by simp⟩
  · simp only [host, front, a.same]
    rcases e : h.objs[n]? with _ | o
    · exact .pure ⟨rfl, a⟩
    obtain ⟨z, x, c, s, i, e1, e2, e3, e4, e5, r⟩ := a.get e
    dsimp only
    by_cases c2 : h.latest o.user ≤ now.val + slack
    swap; · simp only [c2, and_false, if_false]; exact .pure ⟨rfl, a⟩
    simp only [c2, and_true, if_true, wrap_map, wrap_call, keeper]
    split
    swap; · exact .pure ⟨rfl, a⟩
    simp only [wrap_map, wrap_call, shim, sealings, Shown.fill, UQ.put, pure_bind, Functor.map_map, map_bind, map_pure]
    refine .same _ fun b => .pure ⟨rfl, ?_⟩
    rcases b with _ | b
    · exact a
    exact a.put (c' := h.count) (List.getElem?_eq_some_iff.1 e).1 ((Put.modify e1 _).trans (.modify (Put.modify e1 _).2.1 _))
      (.modify e2 _) (.modify e3 _) (.modify e4 _) e5 a.count (fun u => (a.clock u).trans (latest_le ..))
      ⟨r.user, r.key, r.mark, ⟨rfl, rfl, by simp [Host.saw]⟩, by rintro _ ⟨⟩ _; exact ⟨rfl, rfl, rfl, ‹_›, fun _ _ => by simp, rfl, rfl⟩⟩
  · simp only [host, front, a.same]
    rcases e : h.objs[n]? with _ | ⟨j, _ | act, t, dr⟩
    iterate 2 exact .pure ⟨rfl, a⟩
    obtain ⟨z, x, ⟨j', tm, la, d⟩, ⟨sl, ls⟩, i, e1, e2, e3, e4, e5, r⟩ := a.get e
    simp only [e2]
    split
    swap; · exact .pure ⟨rfl, a⟩
    rename_i ok
    obtain ⟨lz, rfl, rfl, win, cn, zd, ed⟩ := r.live act rfl ok.1
    obtain rfl : d = dr := ed
    obtain rfl := r.user
    obtain rfl : sl = x.1 := r.mark
    obtain ⟨bz, rfl, le⟩ := r.began
    have lt := (List.getElem?_eq_some_iff.1 e).1
    have nm : ∀ e f, w.name own (.step n e f) = i := fun _ _ => by simp [View.name, List.getD, e5]
    have tail : ∀ (ev1 : Event) (κ' : Keeper), κ'.objs = κ.objs →
        κ'.count = Function.update h.count j' (stored (h.count j') ev fault act).2 → (∀ u, κ'.clock u ≤ h.latest u) →
        ∀ d', d' = (d || asks (some act)) → Bis (Tied l own keys)
        ((fun o => ((o.1, if o.1.2.isSome then { h.saw n j' o.1.2 clock.val (d || asks (some act)) with
            count := Function.update h.count j' (stored (h.count j') ev fault act).2 } else h), o.2)) <$>
          (call (RG := UQ.Ans Leak) (.step n ev1 fault) >>= rest (M := M) v n z.began clock (z.drawn || asks (some act))))
        (call (RG := UQ.Ans Leak) (.step n ev1 fault) >>= fun r =>
          wrap (sealings mac own keys) (wrap (keeper l false)
            (if Stale x.2 clock ∧ r.2.any (timed (d || asks (some act))) then
              (fun _ => ((([] : List Leak), some (.Fail .Network)), f.saw n j' (some (.Fail .Network)) clock.val (d || asks (some act)), p)) <$>
                call (RG := UQ.Ans Leak) (abandon n x.2)
            else pure (([], r.2), if r.2.isSome then f.saw n j' r.2 clock.val (d || asks (some act)) else f, p))
            (if r.2.isSome then { κ' with objs := κ'.objs.set n ⟨j', x.2.val, r.2, d'⟩ } else κ))
            (w.note own (.step n ev1 fault) r)) := fun ev1 κ' ko kc kk d' hd => by
      rw [← hd, show z.drawn = d from zd, ← hd]
      rw [map_bind]
      refine .same _ fun ⟨lk, b⟩ => ?_
      rw [bz]
      simp only [rest]
      have ck := fun a u => (kk u).trans (latest_le h n j' a clock.val d' u)
      have le' := fun a => le.trans (latest_le h n j' a clock.val d' j')
      split
      · rename_i st
        obtain ⟨b, rfl⟩ : ∃ y, b = some y := by cases b <;> simp_all
        simp only [abandon, wrap_map, wrap_call, keeper, if_pos win, sealings, Shown.fill, UQ.put, pure_bind,
          Functor.map_map, map_bind, map_pure]
        refine .same _ fun b' => .pure ⟨rfl, ?_⟩
        have p0 := Put.modify e1 fun y => { y with drawn := d' }
        have p1 := p0.trans (.modify p0.2.1 fun y => { y with last := some b })
        have p3 : Put κ.objs (κ'.objs.set n ⟨j', x.2.val, some b, d'⟩) n ⟨j', x.2.val, some b, d'⟩ := by
          rw [ko]; exact .set e3 _
        have p4 := Put.modify e4 fun y => (y.1, some b)
        cases b'
        · exact a.put lt p1 (.refl e2) p3 p4 e5 kc (ck _) ⟨rfl, r.key, rfl, ⟨bz, rfl, le' _⟩, by simp [ended]⟩
        · exact a.put lt (p1.trans (.modify p1.2.1 _)) (.refl e2) (p3.trans (.modify p3.2.1 _))
            (p4.trans (.modify p4.2.1 _)) e5 kc (ck _) ⟨rfl, r.key, rfl, ⟨bz, rfl, le' _⟩, by simp [ended]⟩
      · rename_i st
        refine .pure ⟨rfl, ?_⟩
        rcases b with _ | b
        · exact a
        have p3 : Put κ.objs (κ'.objs.set n ⟨j', x.2.val, some b, d'⟩) n ⟨j', x.2.val, some b, d'⟩ := by
          rw [ko]; exact .set e3 _
        have p0 := Put.modify e1 fun y => { y with drawn := d' }
        refine a.put lt (p0.trans (.modify p0.2.1 _)) (.refl e2) p3 (.modify e4 _) e5 kc (ck _)
          ⟨rfl, r.key, rfl, ⟨bz, rfl, le' _⟩, ?_⟩
        rintro _ ⟨⟩ _
        refine ⟨rfl, rfl, rfl, win, fun c dd => ?_, rfl, rfl⟩
        have : timed d' b := by cases b <;> simp_all [counts, timed]
        simp only [Stale, Option.any_some, this, and_true] at st
        dsimp only; omega
    have sh : ∀ ev0, shim (M := M) (Leak := Leak) code (keyOf own keys) mac short k (.step n ev0 fault, clock) v =
        alone (hon (supply mac short z.key ev0 (some act))) >>= fun ev' =>
          call (RG := UQ.Ans Leak) (.step n ev' fault)   >>= rest v n z.began clock (z.drawn || asks (some act)) := fun _ => by
      simp only [shim, e1, lz]; rfl
    choose κ' an ko kc kk using fun ev' => answer_stored a hs (d := d) ev ev' fault ok.2 cn le
    have fe : (alone (hon (supply mac short z.key (stored (h.count j') ev fault act).1 (some act))) :
        M.Adv UQ (UQ.Ans Leak) Event) = alone (hon (offer mac short x.1 ev act)) >>= fun ev' =>
          w.1.fill (keyed mac (List.ofFn (keys (i)))) (.step n (stored (h.count j') ev' fault act).1 fault) := by
      rw [r.key]
      simp only [Shown.fill, e4]
      cases x.1 <;> cases act <;>
        simp [supply, offer, stored, keyed, hon_map, alone_map, Functor.map_map, Function.comp_def]
    simp only [wrap_map, wrap_call, sh, fe, wrap_bind, wrap_alone, bind_map_left, keeper, e3, an, sealings, UQ.put, nm,
      map_bind, bind_assoc, pure_bind, wrap_pure, Comp.pure_def]
    refine .same _ fun ev' => .same _ fun ev1 => ?_
    have := tail ev1 (κ' ev') (ko ev') (kc ev') (kk ev') (d || match act with | .Random _ => true | _ => false)
      (by cases act <;> rfl)
    simp only [map_bind] at this
    exact this
  · simp only [host, front, shim, wrap_map, wrap_call, keeper, sealings, Shown.fill, UQ.put, pure_bind, Functor.map_map,
      map_bind, map_pure]
    exact .same _ fun b => .pure ⟨rfl, a⟩
  · simp only [host, front, shim, wrap_map, wrap_call, keeper, sealings, Shown.fill, UQ.put, pure_bind, Functor.map_map,
      map_bind, map_pure]
    exact .same _ fun b => .pure ⟨rfl, a⟩

theorem join_all {α} (hs : 3000 + 2 * slack ≤ l.skew) (A : M.Adv Timed (Timed.Ans Leak) α) (a : All l own keys h v f p κ w) :
    Bis (Tied l own keys) (wrap (shim code (keyOf own keys) mac short k) (wrap (host l slack) A h) v)
      (wrap (sealings mac own keys) (wrap (keeper l false) (wrap (front slack code mac short k) A (f, p)) κ) w) := by
  induction A generalizing h v f p κ w with
  | pure x => exact .pure ⟨rfl, a⟩
  | sample q g ih => exact .sample q fun r => ih r a
  | query q g ih =>
    rcases q with q | q
    · exact .query _ fun r => ih r a
    · rw [show Comp.query (.inr q) g = call (RG := Timed.Ans Leak) q >>= g from rfl]
      simp only [wrap_bind, wrap_call]
      refine (join_call hs q a).bind ?_
      rintro ⟨⟨x, h⟩, v⟩ ⟨⟨⟨_, f, p⟩, κ⟩, w⟩ ⟨rfl, a⟩
      exact ih _ a

variable {T K St Sk E : Type} {I : sylvanite_core.scheme.Scheme T K St Sk E} {S : Scheme Q R Leak} {H : ∀ q, R q}
  {𝒪 : List Byte → Block} [Hashing 𝒪] [Fintype ι] [DecidableEq ι]

theorem joins (hM : M.Fixed H) : Joins l slack I code own mac short S 𝒪 H M := by
  intro ρ sh hm hs k b A
  have e : ∀ B : M.Adv UQ (UQ.Ans Leak) Bool, armed mac own l B = Comp.coin (PMF.uniformOfFintype (Keys ι)) >>= fun keys =>
      Prod.fst <$> wrap (sealings mac own keys) (kept l false B) ([], []) := fun B => by
    simp only [← Wh.kept_sealings]; rfl
  simp only [hosted, Whole.game, e, wrap_bind, serve_bind, wrap_coin, serve_map, serve_coin, bind_map_left, map_bind,
    run_coin_bind]
  congr 1; funext keys
  rw [← serve_map, drives hM _ ρ sh hm, ← serve_map]
  congr 5
  simp only [kept, fronted, wrap_map, Functor.map_map]
  exact ((join_all hs A (h := {}) (v := []) (f := {}) (p := []) (κ := {}) (w := ([], []))
    ⟨⟨rfl, rfl⟩, rfl, fun _ => le_rfl, by simp, by simp⟩).map fun _ _ x => x.1).eq

omit [Hashing 𝒪] [Fintype ι] [DecidableEq ι]
variable {α : Type} {A : M.Adv Timed (Timed.Ans Leak) α} {n m d : ℕ}

theorem offer_bound (hm : ∀ k m, (mac k m).QBound d) (hs : ∀ pk, (short pk).QBound d) (sl ev a) :
    (offer mac short sl ev a).QBound d := by
  cases sl <;> cases a <;> first | exact .pure .. | exact (hm ..).map _ | exact (hs ..).map _

/-- A query of `front` makes the same call and at most one more, which starts an operation. -/
theorem cost_front {w : (M.E ⊕ Q) ⊕ UQ → ℕ} {u : UQ → ℕ} {c : ℕ} (hu : Wh.Blind u) (h : ∀ q, w (.inr q) ≤ u q)
    (hn : ∀ c c' j, u (.new c j) = u (.new c' j)) (h0 : ∀ n t, u (abandon n t) = 0)
    (ho : ∀ sl ev a, (alone (hon (offer mac short sl ev a)) : M.Adv UQ (UQ.Ans Leak) _).Cost w c) (q : Timed) (s) :
    (front (M := M) (Leak := Leak) slack code mac short k q s).Cost w (c * Un.wStep q.1 + u q.1) := by
  have ask : ∀ q, (call (M := M) (RG := UQ.Ans Leak) q).Cost w (u q) := fun q => (Comp.Cost.ask ..).mono (h q)
  obtain ⟨s, p⟩ := s
  obtain ⟨⟨cfg, j⟩ | ⟨n, op, field, origin, now⟩ | ⟨n, ev, fault⟩ | j | ⟨j, j'⟩, clock⟩ := q <;> simp only [front]
  · cases admitted code k cfg
    exacts [.pure .., ((ask _).map _).mono (by simp [hn _ cfg])]
  · repeat' split
    exacts [((ask _).map _).mono (by simp), .pure .., .pure ..]
  · split
    swap; · exact .pure ..
    split
    swap; · exact .pure ..
    refine ((ho ..).bind fun e => ((ask _).mono (hu n e ev fault).le).bind (m := 0) fun r => ?_).mono (by simp [Un.wStep])
    split
    exacts [((ask _).map _).mono (h0 ..).le, .pure ..]
  all_goals exact ((ask _).map _).mono (by simp)

theorem fronted_hashes (hm : ∀ k m, (mac k m).QBound d) (hs : ∀ pk, (short pk).QBound d) (h : Hashes A n)
    (h' : Calls A (Un.wStep ·.1) m) : Hashes (fronted slack code mac short k A) (n + d * m) :=
  (Hashes.wrap (fun q s => cost_front (u := fun _ => 0) (fun _ _ _ _ => rfl) (fun _ => le_rfl) (fun _ _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ _ => Hashes.hon (offer_bound hm hs ..)) q s) h (h'.smul d) _).map _

theorem fronted_calls {u : UQ → ℕ} (hu : Wh.Blind u) (hn : ∀ c c' j, u (.new c j) = u (.new c' j))
    (h0 : ∀ n t, u (abandon n t) = 0) (h : Calls A (u ·.1) n) : Calls (fronted slack code mac short k A) u n :=
  (Calls.wrap (fun q s => (cost_front (c := 0) hu (fun _ => le_rfl) hn h0 (fun _ _ _ => Calls.alone ..) q s).mono (by simp))
    h _).map _

end Sylvanite.Impl.Tok.Engine
