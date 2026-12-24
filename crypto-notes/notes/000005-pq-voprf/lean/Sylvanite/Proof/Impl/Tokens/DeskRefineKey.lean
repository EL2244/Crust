import Sylvanite.Proof.Impl.Tokens.DeskRefineKeyOpen
import Sylvanite.Proof.Impl.Tokens.DeskRefineKeyCalls
/-! The steps on the key: reading, fetching and storing it. -/
open Aeneas Aeneas.Std ENNReal sylvanite_tokens
namespace Sylvanite.Tok.Desk
open Final hiding Bytes
open Final.Model Final.Scheme machine Impl Impl.Tok Impl.Tok.Cl Engine Gate Tok.Ind Sylvanite.Ind
open Visits (landed)
set_option linter.unusedSectionVars false
variable {Q : Type} {R : Q → Type} {Leak : Type} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
  {S : Scheme Q R Leak} {Λ : Keys.Lists} {Z : Ctx S Λ}

private theorem at_same (a : Whole) (i x) : (seatIn a i x).seats true i = x := by simp [put]
private theorem twice (a : Whole) (i x y) : seatIn (seatIn a i x) i y = seatIn a i y := by simp [seatIn, put]
private theorem store_self (w : Hall Λ) (n) : w = w.store n { w.users n with key := (w.users n).key } := by simp [Hall.store]

theorem landed_busy {b now} {y : Client.Next L Unit Unit Stock} (e : ended (rust y.2.2) = false) : (landed b now y).busy =
    some { b with pos := hollow y.2.1, todo := rust y.2.2, swap := writes y.2.2, asked := now.val } := by simp [landed, e]

section
variable {n i : ℕ} {broken now} {s : ℕ → Whole} {a : Whole} {σ c ev fault cf b act e σ₁ c₁ m pos y no}
  (hs : s n = a) (hno : a.no = no) (hc : a.cfg = some cf) (hb : a.seats true i = ⟨m, some b⟩) (r : Ind.Reads 300 σ.time cf.2 now)
  (t : b.todo = act) (l : counts act = false ∧ asks act = false) (p : Performs Z (i % 3) a b ev fault σ act c ((e, a, b, σ₁), c₁))
  (f : filled (cfgV (completed cf.1)) σ b (no, true, i) = pos) (hy : Client.step (cfgV (completed cf.1)) m pos e = y)
  {x : Action} (rx : rust y.2.2 = x) (nh : ∀ x, y.2.2 ≠ .header x) (nt : ∀ d, timed d x = false)
include hs hno hc hb r t l p f hy rx nh nt

theorem last' {fuel} (o : inward x = false) : Runs' Z n i broken now fuel s σ c ev fault x
    (seatIn a i (landed b now y)) (σ₁.keep (no, true, i) cf.1.sealed act e) c₁ := by
  subst hs hno t rx f
  simpa only [l.2, Bool.or_false] using runs_last (broken := broken) (fuel := fuel) hc (congrArg (·.busy) hb) r l.1 p (by rw [hb]; exact hy) nh nt o

theorem more' {fuel act' x' σ' c'} (o : inward x = true ∧ draws x = false)
    (k : ∀ s' : ℕ → Whole, (s' n).cfg = some cf → (s' n).no = no →
      (s' n).seats true i = ⟨y.1, some { b with pos := hollow y.2.1, todo := x, swap := writes y.2.2, asked := now.val }⟩ →
      Runs' Z n i broken now fuel s' (σ₁.keep (no, true, i) cf.1.sealed act e) c₁ failed none act' (seatIn (s' n) i x') σ' c') :
    Runs' Z n i broken now (fuel + 1) s σ c ev fault act' (seatIn a i x') σ' c' := by
  subst hs hno t rx f
  have en : ended (rust y.2.2) = false := by generalize rust y.2.2 = z at o; cases z <;> first | rfl | cases o.1
  refine runs_more hc (congrArg (·.busy) hb) r l.1 p (by rw [hb]; exact hy) nh nt o.1 o.2 ?_
  have := k (Function.update s n (seatIn (s n) i _)) (by rw [Function.update_self]; exact hc) (by rw [Function.update_self])
    (by rw [Function.update_self]; exact at_same ..)
  rw [Function.update_self, twice] at this
  simpa only [l.2, Bool.or_false, landed, en, Bool.false_eq_true, if_false] using this
end

theorem stored_len {sealed no ref y} (hk : Z.k ∈ kinds) (h : Stored Z sealed no ref y) : num(digestBytes) ≤ y.length ∧ y.length ≤ 2 ^ 24 := by
  obtain ⟨pk, l, ck, sh, a, -, b, c, d⟩ := h
  have := (kind_pk hk).1
  split at d
  · obtain ⟨t, g, rfl⟩ := d; have := Z.keeps.tag _ _ _ g; simp; omega
  · subst d; exact ⟨Z.keeps.long _ _ _ _ a, by omega⟩

theorem goes_keep : Goes .keep := by
  rintro Q R Leak _ _ _ S Λ Z N ⟨w, ⟨s, σ⟩, cc⟩ ⟨⟨t, τ, zs⟩, cc'⟩ h r j c - K hj hc hp g - tm
  obtain ⟨cl, b, k, now, O, fin⟩ := keyed_open K hj hc (by rw [hp]; decide) g tm
  have G := K.glob
  have d := O.doing
  simp only [Doing, hp, O.key.1, Option.some.injEq, exists_eq_left'] at d
  obtain ⟨old, y, ⟨e₁, e₂, e₃⟩, room, lo, eo, v₂, v₃⟩ := d
  have hk : Z.k ∈ kinds := O.set.kind ▸ O.set.ok.kind
  obtain ⟨u, rfl⟩ := ex_vec (x := old) (by omega)
  obtain ⟨v, rfl⟩ := ex_vec (x := y) (by have := (stored_len hk v₃).2; omega)
  rw [rust_swap1] at e₂
  have ek := (eo O.live).symm
  have p := perf_swap1 (Z := Z) (j := (3 * h + cl.shelf) % 3) (ev := r.ev) (fault := r.fault) (σ := σ) (c := cc) (v := v) e₃ ek
  have gh : noted' w cl (s j.owner) b.pos r.fault = w.store j.owner { w.users j.owner with
      key := if r.fault ≠ some false then some k.key else (w.users j.owner).key } := by
    simp only [noted', e₁, O.todo, e₂, ek, true_and, O.own]; split
    exacts [rfl, store_self ..]
  have ky : (if r.fault ≠ some false then some k.key else (w.users j.owner).key) = (w.users j.owner).key ∧
        (if r.fault ≠ some false then vV v else (s j.owner).key) = (s j.owner).key ∧ (j.phase = .keep → r.fault = some false) ∨
      j.phase = .keep ∧ r.fault ≠ some false ∧ (if r.fault ≠ some false then some k.key else (w.users j.owner).key) = some k.key ∧
        (cc.keys.lookup k.key).isSome ∧ Stored Z (cfgV (completed c.1)).sealed (s j.owner).no k.key
          (if r.fault ≠ some false then vV v else (s j.owner).key) := by
    by_cases x : r.fault = some false
    · simp [x]
    · simp only [ne_eq, x, not_false_eq_true, if_true]; exact .inr ⟨hp, trivial, trivial, v₂, v₃⟩
  have g₁ := And.intro (rfl (a := σ.time)) (And.intro (rfl (a := σ.users)) (And.intro (rfl (a := τ.users))
    (And.intro G.counts.2.2 (rfl (a := σ.chosen)))))
  simp only [e₂] at fin
  rcases f : r.fault.isSome
  · rw [f] at p
    have run := runs_last (broken := r.broken) (fuel := 17) O.cfg O.busy O.reads (by rw [e₂]; rfl) (e₂ ▸ p)
      (y := (((s j.owner).seats true (3 * h + cl.shelf)).mem, .beginRead _ k 0, .read 3)) (by simp only [filled, e₁]; rfl) nofun
      (fun _ => by rw [rust_read3]; rfl) (by rw [rust_read3]; rfl)
    simp only [rust_read3, e₂, Notes.keep] at run
    refine fin run (by simp only [refill, hp, f]; rfl) .count (by rw [hp]; decide) gh g₁ ⟨G.core, fun _ x => x⟩ ky fun _ => ?_
    refine ⟨_, landed_busy (by rw [rust_read3]; rfl), rfl, rust_read3.symm, by simp [O.new, asks], ?_⟩
    simp only [Doing, O.key.1, Option.some.injEq, exists_eq_left']
    exact ⟨⟨rfl, trivial, trivial⟩, room⟩
  · rw [f] at p
    have run := runs_last (broken := r.broken) (fuel := 17) O.cfg O.busy O.reads (by rw [e₂]; rfl) (e₂ ▸ p)
      (y := Client.stop ((s j.owner).seats true (3 * h + cl.shelf)).mem .store) (by simp only [filled, e₁]; rfl) nofun
      (fun _ => by rw [Client.stop, Visits.rust_store]; rfl) (by rw [Client.stop, Visits.rust_store]; rfl)
    simp only [Client.stop, Visits.rust_store, e₂, Notes.keep] at run
    exact fin run (by simp only [refill, hp, f]; rfl) (.fail _) (by rw [hp]; decide) gh g₁ ⟨G.core, fun _ x => x⟩ ky fun x => (x rfl).elim

theorem toBytes_err {ev : Event} {n e} (h : (plain ev).toBytes n = .error e) : ∃ x, errV x = e := by
  cases ev <;> simp only [Ind.plain, eventV, Client.BEvent.plain, Client.Event.map, Client.Event.toBytes, Client.Event.err] at h
  case Bytes => split at h <;> cases h; exact ⟨.Malformed, rfl⟩
  case Failed x => cases h; exact ⟨x, rfl⟩
  all_goals cases h; exact ⟨.Malformed, rfl⟩

theorem toBytes_ok {e : Ev} {n x} (h : e.toBytes n = .ok x) : e = .bytes x ∧ x.length ≤ n := by
  cases e <;> simp only [Client.Event.toBytes, reduceCtorEq] at h
  split at h <;> cases h; exact ⟨rfl, ‹_›⟩

theorem goes_fetch : Goes .fetch := by
  rintro Q R Leak _ _ _ S Λ Z N ⟨w, ⟨s, σ⟩, cc⟩ ⟨⟨t, τ, zs⟩, cc'⟩ h r j c - K hj hc hp g - tm
  obtain ⟨cl, b, k, now, O, fin⟩ := keyed_open K hj hc (by rw [hp]; decide) g tm
  have G := K.glob
  have d := O.doing
  simp only [Doing, hp, O.key.1, Option.some.injEq, exists_eq_left'] at d
  obtain ⟨old, ⟨e₁, e₂, e₃⟩, room, lo, eo⟩ := d
  have hk : Z.k ∈ kinds := O.set.kind ▸ O.set.ok.kind
  have pk₀ := (kind_pk hk).1
  obtain ⟨u, hu⟩ := ex_vec (x := Client.keyUrl (cfgV (completed c.1)) k) (by have := url_len O.set.ok O.key.2.1; omega)
  obtain ⟨o, rfl⟩ := ex_vec (x := old) (by omega)
  obtain ⟨kv, hkv⟩ := ex_vec (x := k.key) (by have := entry_len O.key.2.1; omega)
  have : ∃ n : Usize, n.val = Z.k.maxPublicKey := ⟨.ofNatCore _ (by scalar_tac), UScalar.ofNatCore_val_eq _⟩
  obtain ⟨n, hn⟩ := this
  rw [← hu, ← hn, rust_get'] at e₂
  obtain ⟨q, hq⟩ : ∃ q, q = { Client.plan (cfgV (completed c.1)) 1 j.cell cl.began with key := some k, url := (zs h).url } := ⟨_, rfl⟩
  rw [← hq] at e₁
  have gh : noted' w cl (s j.owner) b.pos none = w.store j.owner { w.users j.owner with key := (w.users j.owner).key } := by
    simp only [noted', e₁]; exact store_self ..
  have g₁ := And.intro (rfl (a := σ.time)) (And.intro (rfl (a := σ.users)) (And.intro (rfl (a := τ.users))
    (And.intro G.counts.2.2 (rfl (a := σ.chosen)))))
  simp only [e₂, Bool.false_eq_true, if_false] at fin
  have fin := fun act seat σ₂ cc₂ o p' z' τ₂ cc₂' a b c d e f => @fin act (s j.owner).key seat σ₂ cc₂ o p' z' τ₂ cc₂' _ a b c d gh e f
    (.inl ⟨rfl, rfl, by simp [hp]⟩)
  generalize hm : ((s j.owner).seats true (3 * h + cl.shelf)).mem = m
  have hb : (s j.owner).seats true (3 * h + cl.shelf) = ⟨m, some b⟩ := by rw [← hm, ← O.busy]
  have one := fun y hy x rx nh nt => And.intro
    (last' (Z := Z) (broken := r.broken) (fault := none) (fuel := 17) (y := y) (x := x) rfl rfl O.cfg hb O.reads e₂ ⟨rfl, rfl⟩ (perf_get (ev := r.ev) (c := cc) e₃ u n)
      (pos := .keyGet q k (vV o)) (by simp only [filled, e₁]) hy rx nh nt)
    fun act' x' σ' c' => more' (Z := Z) (broken := r.broken) (fault := none) (fuel := 16) (y := y) (x := x) (act' := act') (x' := x') (σ' := σ') (c' := c')
      rfl rfl O.cfg hb O.reads e₂ ⟨rfl, rfl⟩ (perf_get (ev := r.ev) (c := cc) e₃ u n) (pos := .keyGet q k (vV o)) (by simp only [filled, e₁]) hy rx nh nt
  have mk : (cfgV (completed c.1)).kind.maxPublicKey = Z.k.maxPublicKey := by rw [O.set.kind]
  rcases ht : (plain r.ev).toBytes Z.k.maxPublicKey with e | pk
  · obtain ⟨x, rfl⟩ := toBytes_err ht
    exact fin _ _ _ _ _ _ _ _ _ ((one (Client.stop m (errV x)) (by simp only [Client.step, mk, ht, Client.orStop]) _ (Visits.rust_fail x)
      nofun fun _ => rfl).1 rfl) (by simp only [refill, hp, ht]; rfl) (.fail _) (by rw [hp]; decide) g₁ ⟨G.core, fun _ x => x⟩
      fun x => (x rfl).elim
  obtain ⟨-, lp⟩ := toBytes_ok ht
  obtain ⟨pv, rfl⟩ := ex_vec (x := pk) (by omega)
  replace one := fun act' x' σ' c' => (one (m, .keyNew q k (vV o) (vV pv), .validate k.key (vV pv))
    (by simp only [Client.step, mk, ht, Client.orStop]) _ (hkv ▸ rust_validate' kv pv) nofun fun _ => rfl).2 act' x' σ' c' ⟨rfl, rfl⟩
  obtain ⟨⟨l, _ | ck⟩, gv⟩ := Z.keeps.validate (vV pv) (vV kv)
  · have run := one _ _ _ _ fun s' c' n' b' => last' rfl n' c' b' O.reads rfl ⟨rfl, rfl⟩ (perf_invalid gv) (pos := .keyNew q k (vV o) (vV pv)) rfl
      (y := Client.stop m (.oprf 0)) rfl (Visits.rust_fail (.Oprf 0#u8)) nofun (fun _ => rfl) rfl
    refine fin _ _ _ _ _ _ _ _ cc' run ?_ (.fail _) (by rw [hp]; decide) g₁
      ⟨G.core, fun _ x => x⟩ fun x => (x rfl).elim
    have kz := O.key.1
    generalize zs h = z at kz ⊢
    rw [hkv] at gv
    obtain ⟨_, _, _, _, _⟩ := z
    subst kz
    simp only [refill, hp, ht, Option.elim_some, Ind.flat_bind]
    erw [Ind.flat_call]
    refine gives_bind (core_full gv) ?_
    simp; rfl
  obtain ⟨sh, gs⟩ := Z.keeps.fine.short (vV pv)
  have rf : S.cref ck = vV kv := Z.keeps.fine.ref _ _ l ck (by rw [May, gv]; simp)
  have sim (out : Move) (e : out = match (plain (ofBytes sh)).toBytes Z.k.maxPublicKey with
        | .error e => ending (.fail e) (zs h) τ
        | .ok _ => (.swap 1, .keep, zs h, τ)) :
      Gives Z.H (flat (core Z.X false Z.r) (refill (M := rom Q R) (Leak := Leak) Z.k Z.short c.1 j.cell j.began (w.now.1 + r.jitter) r
        (bit Z.P c.2 j w.now.1 r.jitter) (zs h) τ j.phase) cc') (out, { cc' with keys := cc'.keys ++ [(S.cref ck, ck)] }) := by
    have kz := O.key.1
    generalize zs h = z at kz e ⊢
    rw [hkv] at gv
    obtain ⟨_, _, _, _, _⟩ := z
    subst kz
    simp only [refill, hp, ht, Option.elim_some, Ind.flat_bind]
    erw [Ind.flat_call]
    refine gives_bind (core_full gv) ?_
    simp only [Option.map_some, Option.isNone_some, Bool.false_eq_true, if_false, Ind.flat_bind, Ind.flat_hon]
    exact gives_bind (gives_map _ gs) (e ▸ rfl)
  have g₂ (z : Ind.Notes) (e : z.toShared = σ.toShared ∧ z.chosen = σ.chosen) : z.time = σ.time ∧ z.users = σ.users ∧
      τ.users = τ.users ∧ τ.starts = z.starts ∧ z.chosen = σ.chosen :=
    ⟨congrArg (·.time) e.1, congrArg (·.users) e.1, rfl, G.counts.2.2.trans (congrArg (·.starts) e.1).symm, e.2⟩
  have g₃ : (cc.sessions = cc'.sessions ∧ cc.rejected = cc'.rejected ∧
      ∀ r, (cc.keys ++ [(S.cref ck, ck)]).lookup r = (cc'.keys ++ [(S.cref ck, ck)]).lookup r) ∧
      ∀ r, (cc.keys.lookup r).isSome → ((cc.keys ++ [(S.cref ck, ck)]).lookup r).isSome :=
    ⟨⟨G.core.1, G.core.2.1, fun r => by rw [lookup_snoc, lookup_snoc, show cc.keys.lookup r = _ from G.core.2.2 r]⟩,
      fun r x => by simp [lookup_snoc, x]⟩
  have kp (e : Ev) (x sl) : (Notes.keep { σ with valid := σ.valid ++ [vV kv] } x sl (.Validate kv pv) e).toShared = σ.toShared ∧
      (Notes.keep { σ with valid := σ.valid ++ [vV kv] } x sl (.Validate kv pv) e).chosen = σ.chosen := by
    cases e <;> exact ⟨rfl, rfl⟩
  rcases hs₂ : (plain (ofBytes sh)).toBytes Z.k.maxPublicKey with e | sv
  · obtain ⟨x, rfl⟩ := toBytes_err hs₂
    have run := one _ _ _ _ fun s' c' n' b' => last' rfl n' c' b' O.reads rfl ⟨rfl, rfl⟩ (perf_valid gv gs) (pos := .keyNew q k (vV o) (vV pv)) rfl
      (y := Client.stop m (errV x)) (by simp only [Client.step, mk, hs₂, Client.orStop]) (Visits.rust_fail x) nofun (fun _ => rfl) rfl
    exact fin _ _ _ _ _ _ _ _ _ run       (sim _ (by rw [hs₂]; rfl)) (.fail _) (by rw [hp]; decide) (g₂ _ (kp ..)) g₃ fun x => (x rfl).elim
  obtain ⟨eb, ls⟩ := toBytes_ok hs₂
  obtain rfl : sh = some sv := by
    rcases sh with _ | x
    · cases eb
    · by_cases y : x.length ≤ Usize.max
      · have : eventV (ofBytes (some x)) = .bytes x := by rw [Un.ofBytes_view]; simp [Pub.ofBytes, y, Option.filter]
        rw [Ind.plain, this] at eb; cases eb; rfl
      · simp only [ofBytes, toVec, Option.bind_some, dif_neg y] at eb; cases eb
  have hl : ((cc.keys ++ [(S.cref ck, ck)]).lookup k.key).isSome := by simp [lookup_snoc, rf, ← hkv]
  have go {y yv m'} {b' : Busy} (e : vV yv = y) (q' : b'.began = b.began ∧ b'.drawn = b.drawn ∧ b'.opened = b.opened)
      (st : Stored Z (cfgV (completed c.1)).sealed (s j.owner).no k.key y) :
      let seat := landed b' now (m', .keySwap q k, .swap 1 (vV o) y)
      ∃ b', seat.busy = some b' ∧ b'.began = b.began ∧ .Swap 1#u8 o yv = b'.todo ∧ (b'.drawn = false ∧ b'.opened = []) ∧
        Doing Z ⟨w.now.1, w.issued, fun r => ((cc.keys ++ [(S.cref ck, ck)]).lookup r).isSome⟩ (cfgV (completed c.1)) cl.began
          (seatIn (s j.owner) (3 * h + cl.shelf) seat) { j with phase := .keep } (zs h) b' := by
    subst e
    refine ⟨_, landed_busy (by rw [rust_swap1]; rfl), q'.1, (rust_swap1 ..).symm, by simp [O.new, q'], ?_⟩
    simp only [Doing, O.key.1, Option.some.injEq, exists_eq_left']
    exact ⟨_, _, ⟨hq ▸ rfl, rfl, rfl⟩, room, lo, eo, hl, st⟩
  rcases sl : (cfgV (completed c.1)).sealed
  · have run := one _ _ _ _ fun s' c' n' b' => last' rfl n' c' b' O.reads rfl ⟨rfl, rfl⟩ (perf_valid gv gs) (pos := .keyNew q k (vV o) (vV pv)) rfl
      (y := ({ m with loaded := k.key }, .keySwap q k, .swap 1 (vV o) (vV pv)))
      (by simp only [Client.step, mk, hs₂, Client.orStop, sl]; rfl) (rust_swap1 ..) nofun (fun _ => rfl) rfl
    refine fin _ _ _ _ _ _ _ _ _ run       (sim _ (by rw [hs₂])) (.swap ..) (by rw [hp]; decide) (g₂ _ (kp ..)) g₃ fun _ => go rfl ⟨rfl, rfl, rfl⟩ ?_
    exact ⟨_, l, ck, sv, hkv ▸ gv, gs, lp, ls, by simp [sl]⟩
  · obtain ⟨tv, htv⟩ := ex_vec (x := Client.keyText L k) (by have := text_len O.key.2.1; omega)
    obtain ⟨tag, gt⟩ := Z.keeps.fine.mac (.replicate (s j.owner).no 0) (vV tv)
    have lt := Z.keeps.tag _ _ _ gt
    obtain ⟨yv, hyv⟩ := ex_vec (x := sv ++ tag) (by simp; omega)
    have sc : c.1.sealed = true := by rw [← sl]; unfold completed; cases (val (kind.kind c.1.kind.value)).join <;> rfl
    have run := one _ _ _ _ fun s' c' n' b' => more' rfl n' c' b' O.reads rfl ⟨rfl, rfl⟩ (perf_valid gv gs) (pos := .keyNew q k (vV o) (vV pv)) rfl
      (y := ({ m with loaded := k.key }, .keySeal q k (vV o) sv, .seal (Client.keyText L k)))
      (by simp only [Client.step, mk, hs₂, Client.orStop, sl]; rfl) (htv ▸ rust_seal' tv) nofun (fun _ => rfl) ⟨rfl, rfl⟩
      fun s'' c'' n'' b'' => last' rfl n'' c'' b'' (σ := Notes.keep { σ with valid := σ.valid ++ [vV kv] } ((s j.owner).no, true, 3 * h + cl.shelf) c.1.sealed (.Validate kv pv)
        (plain (ofBytes (some sv)))) (by rw [eb]; exact O.reads) rfl ⟨rfl, rfl⟩
        (perf_seal (y := tag) (by rw [n'']; exact gt)) (pos := .keySeal q k (vV o) sv)
        (by simp only [filled, hollow, sl, eb, Notes.keep, sc, if_true, Function.update_self])
        (y := ({ m with loaded := k.key }, .keySwap q k, .swap 1 (vV o) (sv ++ tag)))
        (by simp [Client.step, plain_bytes (show tag.length ≤ 2 ^ 26 by omega), Client.Event.toBytes, lt, Client.orStop])
        (hyv ▸ rust_swap1 o yv) nofun (fun _ => rfl) rfl
    refine fin _ _ _ _ _ _ _ _ _ run       (sim _ (by rw [hs₂])) (.swap ..) (by rw [hp]; decide) (by exact g₂ _ (kp (plain (ofBytes (some sv))) ((s j.owner).no, true, 3 * h + cl.shelf) c.1.sealed)) g₃ fun _ => go hyv ⟨rfl, rfl, rfl⟩ ?_
    refine ⟨_, l, ck, sv, hkv ▸ gv, gs, lp, ls, ?_⟩
    rw [if_pos sl]
    exact ⟨tag, by simpa only [htv, Client.keyText, O.key.2.2.1] using gt, rfl⟩

theorem goes_key : Goes .key := by
  rintro Q R Leak _ _ _ S Λ Z N ⟨w, ⟨s, σ⟩, cc⟩ ⟨⟨t, τ, zs⟩, cc'⟩ h r j c - K hj hc hp g - tm
  obtain ⟨cl, b, k, now, O, fin⟩ := keyed_open K hj hc (by rw [hp]; decide) g tm
  have G := K.glob
  have d := O.doing
  simp only [Doing, hp, O.key.1, Option.some.injEq, exists_eq_left'] at d
  obtain ⟨⟨e₁, e₂, e₃⟩, room⟩ := d
  have hk : Z.k ∈ kinds := O.set.kind ▸ O.set.ok.kind
  have pk₀ := (kind_pk hk).1
  obtain ⟨u, hu⟩ := ex_vec (x := Client.keyUrl (cfgV (completed c.1)) k) (by have := url_len O.set.ok O.key.2.1; omega)
  obtain ⟨kv, hkv⟩ := ex_vec (x := k.key) (by have := entry_len O.key.2.1; omega)
  have : ∃ n : Usize, n.val = Z.k.maxPublicKey := ⟨.ofNatCore _ (by scalar_tac), UScalar.ofNatCore_val_eq _⟩
  obtain ⟨n, hn⟩ := this
  rw [rust_read1] at e₂
  obtain ⟨q, hq⟩ : ∃ q, q = { Client.plan (cfgV (completed c.1)) 1 j.cell cl.began with key := some k, url := (zs h).url } := ⟨_, rfl⟩
  rw [← hq] at e₁
  have gh : noted' w cl (s j.owner) b.pos r.fault = w.store j.owner { w.users j.owner with key := (w.users j.owner).key } := by
    simp only [noted', e₁]; exact store_self ..
  simp only [e₂, if_true] at fin
  have fin := fun act seat σ₂ cc₂ o p' z' a b c d e f => @fin act (s j.owner).key seat σ₂ cc₂ o p' z' τ cc' _ a b c d gh e f
    (.inl ⟨rfl, rfl, by simp [hp]⟩)
  generalize hm : ((s j.owner).seats true (3 * h + cl.shelf)).mem = m
  have hb : (s j.owner).seats true (3 * h + cl.shelf) = ⟨m, some b⟩ := by rw [← hm, ← O.busy]
  have rk := O.recs.key
  have lo : (s j.owner).key.length ≤ 2 ^ 24 := by
    rcases e : (w.users j.owner).key with _ | ref
    · simp [rk.1 e]
    · exact (stored_len hk (rk.2 ref e).2.2).2
  obtain ⟨o, ho⟩ := ex_vec (x := (s j.owner).key) (by omega)
  have p := perf_read1 (Z := Z) (j := (3 * h + cl.shelf) % 3) (ev := r.ev) (fault := r.fault) (σ := σ) (c := cc) (a := s j.owner) e₃ (by omega)
  have one := fun y hy x rx nh nt => And.intro
    (last' (Z := Z) (broken := r.broken) (fuel := 17) (y := y) (x := x) rfl rfl O.cfg hb O.reads e₂ ⟨rfl, rfl⟩ p
      (pos := .keyRead q k) (by simp only [filled, e₁]) hy rx nh nt)
    fun act' x' σ' c' => more' (Z := Z) (broken := r.broken) (fuel := 16) (y := y) (x := x) (act' := act') (x' := x') (σ' := σ') (c' := c')
      rfl rfl O.cfg hb O.reads e₂ ⟨rfl, rfl⟩ p (pos := .keyRead q k) (by simp only [filled, e₁]) hy rx nh nt
  have g₁ := And.intro (rfl (a := σ.time)) (And.intro (rfl (a := σ.users)) (And.intro (rfl (a := τ.users))
    (And.intro G.counts.2.2 (rfl (a := σ.chosen)))))
  have mk : (cfgV (completed c.1)).kind.maxPublicKey = Z.k.maxPublicKey := by rw [O.set.kind]
  rcases f : r.fault.isSome
  swap
  · exact fin _ _ _ _ _ _ _ ((one (Client.stop m .store) (by rw [f]; rfl) _ Visits.rust_store nofun fun _ => rfl).1 rfl)
      (by simp only [refill, hp, f]; rfl) (.fail _) (by rw [hp]; decide) g₁ ⟨G.core, fun _ x => x⟩ fun x => (x rfl).elim
  simp only [f, Bool.false_eq_true, if_false, ← ho] at one
  have st : Client.step (cfgV (completed c.1)) m (.keyRead q k) (.bytes (vV o)) = (if (vV o).length < num(digestBytes) then
      Client.keyGet (cfgV (completed c.1)) m q k (vV o) else if (cfgV (completed c.1)).sealed then
      (m, .keyCheck q k (vV o), .check (Client.keyText L k) (Client.tagOf (vV o))) else (m, .keyOld q k (vV o), .validate k.key (vV o)) :
      Client.Next L Unit Unit Stock) := by
    simp only [Client.step, Client.Event.toBytes, Client.maxRecord, ho, lo, if_true, Client.orStop]
  have rg : rust (Client.keyGet (cfgV (completed c.1)) m q k (vV o) : Client.Next L Unit Unit Stock).2.2 = .Get u n := by
    simp only [Client.keyGet, mk, ← hu, ← hn, rust_get']
  -- the two ways on
  have get {b' : Busy} (q' : b'.began = b.began ∧ b'.drawn = b.drawn ∧ b'.opened = b.opened) (nk : c.2.kept = false)
      (run : Runs' Z j.owner (3 * h + cl.shelf) r.broken now 17 s σ cc r.ev r.fault (.Get u n) (seatIn (s j.owner) (3 * h + cl.shelf)
        (landed b' now (Client.keyGet (cfgV (completed c.1)) m q k (vV o)))) σ cc) :
      Tied Z (.go h r) N (w, (s, σ), cc) ((t, τ, zs), cc') := by
    refine fin _ _ _ _ _ _ _ run (by simp only [refill, hp, f, bit, nk, O.key.1, Option.elim_some, hu, hn]; rfl) (.get ..) (by rw [hp]; decide) g₁
      ⟨G.core, fun _ x => x⟩ fun _ => ⟨_, landed_busy (by rw [rg]; rfl), q'.1, rg.symm, by simp [O.new, q'], ?_⟩
    simp only [Doing, O.key.1, Option.some.injEq, exists_eq_left']
    exact ⟨_, ⟨hq ▸ rfl, by simp only [Client.keyGet, mk], rfl⟩, room, ho ▸ lo, fun _ => ho⟩
  have cnt {b' : Busy} {m' σ₂ cc₂} (q' : b'.began = b.began ∧ b'.drawn = b.drawn ∧ b'.opened = b.opened) (nk : c.2.kept = true)
      (run : Runs' Z j.owner (3 * h + cl.shelf) r.broken now 17 s σ cc r.ev r.fault (.Read 3#u8) (seatIn (s j.owner) (3 * h + cl.shelf)
        (landed b' now (Client.haveKey m' q k))) σ₂ cc₂) (a₁ : σ₂.toShared = σ.toShared ∧ σ₂.chosen = σ.chosen)
      (a₂ : cc₂.sessions = cc.sessions ∧ cc₂.rejected = cc.rejected ∧ ∀ r, cc₂.keys.lookup r = cc.keys.lookup r) :
      Tied Z (.go h r) N (w, (s, σ), cc) ((t, τ, zs), cc') := by
    refine fin _ _ _ _ _ _ _ run (by simp only [refill, hp, f, bit, nk]; rfl) .count (by rw [hp]; decide)
      ⟨congrArg (·.time) a₁.1, congrArg (·.users) a₁.1, rfl, G.counts.2.2.trans (congrArg (·.starts) a₁.1).symm, a₁.2⟩
      ⟨⟨a₂.1.trans G.core.1, a₂.2.1.trans G.core.2.1, fun r => (a₂.2.2 r).trans (G.core.2.2 r)⟩, fun r x => a₂.2.2 r ▸ x⟩
      fun _ => ⟨_, landed_busy (by rw [Client.haveKey, rust_read3]; rfl), q'.1, rust_read3.symm, by simp [O.new, q'], ?_⟩
    · simp only [Doing, O.key.1, Option.some.injEq, exists_eq_left']
      exact ⟨⟨hq ▸ rfl, rfl, rfl⟩, room⟩
  rcases e : (w.users j.owner).key with _ | ref
  · have z : (vV o).length < num(digestBytes) := by rw [ho, rk.1 e]; decide
    exact get ⟨rfl, rfl, rfl⟩ (by simpa [e] using O.kept) ((one _ (st.trans (if_pos z)) _ rg nofun fun _ => rfl).1 rfl)
  obtain ⟨⟨mm, iss⟩, v₂, sd⟩ := rk.2 ref e
  have z : ¬ (vV o).length < num(digestBytes) := by rw [ho]; have := (stored_len hk sd).1; omega
  rw [if_neg z] at st
  have kt : c.2.kept = true ↔ ref = k.key := by simpa [e] using O.kept
  obtain ⟨pk, l, ck, sh, gv, gs, lp, ls, sd⟩ := sd
  rcases sl : (cfgV (completed c.1)).sealed <;> simp only [sl, Bool.false_eq_true, if_false, if_true] at st sd
  · replace one := fun act' x' σ' c' => (one _ st _ (hkv ▸ rust_validate' kv o) nofun fun _ => rfl).2 act' x' σ' c' ⟨rfl, rfl⟩
    rw [← sd, ← ho] at gv gs
    by_cases x : ref = k.key
    · rw [x, ← hkv] at gv
      have rf : S.cref ck = k.key := hkv ▸ Z.keeps.fine.ref _ _ l ck (by rw [May, gv]; simp)
      have run := one _ _ _ _ fun s' c' n' b' => last' rfl n' c' b' O.reads rfl ⟨rfl, rfl⟩ (perf_valid gv gs) (pos := .keyOld q k (vV o)) rfl
        (y := Client.haveKey { m with loaded := k.key } q k) (by rw [plain_bytes (by omega)]; rfl) rust_read3 nofun (fun _ => rfl) rfl
      refine cnt ⟨rfl, rfl, rfl⟩ (kt.2 x) run (by rw [plain_bytes (by omega), hkv]; exact ⟨rfl, rfl⟩) ⟨rfl, rfl, fun y => ?_⟩
      dsimp only
      rw [lookup_snoc, rf]
      by_cases a : y = k.key
      · obtain ⟨_, v⟩ := Option.isSome_iff_exists.1 v₂
        rw [a, ← x, v]; rfl
      · simp [List.lookup, beq_false_of_ne a]
    · obtain ⟨⟨l', _ | ck'⟩, gv'⟩ := Z.keeps.validate (vV o) (vV kv)
      swap; · exact (x (hkv ▸ Z.keeps.binds _ _ _ _ _ _ _ gv gv')).elim
      have run := one _ _ _ _ fun s' c' n' b' => last' rfl n' c' b' O.reads rfl ⟨rfl, rfl⟩ (perf_invalid gv') (pos := .keyOld q k (vV o)) rfl
        (y := Client.keyGet _ m q k (vV o)) rfl rg nofun (fun _ => rfl) rfl
      exact get ⟨rfl, rfl, rfl⟩ (by simpa [x] using kt) run
  obtain ⟨tag, gt, sd⟩ := sd
  have lt := Z.keeps.tag _ _ _ gt
  have bd : Client.body (vV o) = sh ∧ Client.tagOf (vV o) = tag := by rw [ho, sd]; simp [Client.body, Client.tagOf, lt]
  obtain ⟨tv, htv⟩ := ex_vec (x := Client.keyText L k) (by have := text_len O.key.2.1; omega)
  obtain ⟨gv₀, hgv⟩ := ex_vec (x := tag) (by omega)
  obtain ⟨sv, rfl⟩ := ex_vec (x := sh) (by omega)
  rw [bd.2, ← htv, ← hgv] at st
  replace one := fun act' x' σ' c' => (one _ st _ (rust_check' ..) nofun fun _ => rfl).2 act' x' σ' c' ⟨rfl, rfl⟩
  obtain ⟨y, gy⟩ := Z.keeps.fine.mac (.replicate (s j.owner).no 0) (vV tv)
  obtain ⟨l₁, ck₁, g₂, r₂⟩ := Z.keeps.again _ _ _ _ _ gv gs
  have ld : Client.step (cfgV (completed c.1)) m (.keyCheck q k (vV o)) (.flag true) =
      ((m, .keyOld q k (vV o), .load (vV kv) (vV sv)) : Client.Next L Unit Unit Stock) := by
    simp only [Client.step, Client.Event.toFlag, Client.orStop, true_and, not_lt.1 z, if_true, bd.1, hkv]
  by_cases x : ref = k.key
  · have ey : y = vV gv₀ := hgv ▸ gives_uniq gy (by simpa only [htv, Client.keyText, O.key.2.2.1, x] using gt)
    rw [x, ← hkv] at g₂ r₂ v₂
    have run := one _ _ _ _ fun s' c' n' b' => more' rfl n' c' b' O.reads rfl ⟨rfl, rfl⟩ (perf_check (y := y) (by rw [n']; exact gy))
      (pos := .keyCheck q k (vV o)) rfl (y := (m, .keyOld q k (vV o), .load (vV kv) (vV sv))) (by simpa only [ey, decide_true] using ld) (rust_load' ..) nofun (fun _ => rfl) ⟨rfl, rfl⟩
      fun s'' c'' n'' b'' => last' rfl n'' c'' b'' (σ := σ) O.reads rfl ⟨rfl, rfl⟩ (perf_load g₂) (pos := .keyOld q k (vV o)) rfl
        (y := Client.haveKey { m with loaded := k.key } q k) (by rw [if_pos ⟨v₂, congrArg some r₂⟩]; rfl) rust_read3 nofun (fun _ => rfl) rfl
    exact cnt ⟨rfl, rfl, rfl⟩ (kt.2 x) run ⟨rfl, rfl⟩ ⟨rfl, rfl, fun _ => rfl⟩
  have nk : c.2.kept = false := by simpa [x] using kt
  by_cases ey : y = vV gv₀
  · obtain ⟨⟨l₃, o₃⟩, g₃⟩ := Z.keeps.stored (vV sv) (vV kv)
    have no : ¬ ((cc.keys.lookup (vV kv)).isSome ∧ o₃.map S.cref = some (vV kv)) := by
      rintro ⟨-, a⟩
      obtain ⟨ck₃, rfl, a'⟩ := Option.map_eq_some_iff.1 a
      exact x (hkv ▸ Z.keeps.bindsShort _ _ _ _ _ _ _ g₂ g₃ r₂ a')
    have run := one _ _ _ _ fun s' c' n' b' => more' rfl n' c' b' O.reads rfl ⟨rfl, rfl⟩ (perf_check (y := y) (by rw [n']; exact gy))
      (pos := .keyCheck q k (vV o)) rfl (y := (m, .keyOld q k (vV o), .load (vV kv) (vV sv))) (by simpa only [ey, decide_true] using ld) (rust_load' ..) nofun (fun _ => rfl) ⟨rfl, rfl⟩
      fun s'' c'' n'' b'' => last' rfl n'' c'' b'' (σ := σ) O.reads rfl ⟨rfl, rfl⟩ (perf_load g₃) (pos := .keyOld q k (vV o)) rfl
        (y := Client.keyGet _ m q k (vV o)) (by rw [if_neg no]; rfl) rg nofun (fun _ => rfl) rfl
    exact get ⟨rfl, rfl, rfl⟩ nk run
  · have run := one _ _ _ _ fun s' c' n' b' => last' rfl n' c' b' O.reads rfl ⟨rfl, rfl⟩ (perf_check (y := y) (by rw [n']; exact gy))
      (pos := .keyCheck q k (vV o)) rfl (y := Client.keyGet _ m q k (vV o))
      (by simp [Client.step, Client.Event.toFlag, Client.orStop, show ¬ y = bytesV gv₀.val from ey]) rg nofun (fun _ => rfl) rfl
    exact get ⟨rfl, rfl, rfl⟩ nk run

end Sylvanite.Tok.Desk
