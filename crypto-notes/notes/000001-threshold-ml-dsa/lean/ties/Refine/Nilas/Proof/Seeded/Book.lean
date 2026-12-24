import Refine.Nilas.Proof.Seeded.Plan
import Refine.Nilas.Proof.Game.All
/-! # What the core's lines say of its runs, move by move

Each move of the game on fresh bytes keeps `Sound` under good identities. Under `Sound` and `Booked`, a listed Offer on any seed
and bytes gives a run, Commit gives a nonce exactly where `Live` holds, and all moves keep `Booked` with the lines as `coreHost`
sets them. No move but Offer and Commit changes the draws that a run notes. -/
noncomputable section
namespace Refine.Nilas.Seeded
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust nilas Classical Function
open Refine.Nilas.Code

theorem partner {α β : Type} {R : α → β → Prop} {p : PMF α} {q : PMF β} (c : Coupled R 1 0 p q) :
    ∀ x ∈ p.support, ∃ y, R x y := by
  intro x hx
  by_contra hn
  have := c (fun a => ind (¬ ∃ y, R a y)) (fun _ => 0) (fun _ => ind_le_one _) fun a b r => by
    rw [ind_neg (not_not.2 ⟨b, r⟩)]
  rw [mean_const, mul_zero, add_zero, nonpos_iff_eq_zero, mean_ind_eq_zero] at this
  exact this x hx hn

/-- The party, the draw of the share and the draws of the nonces of each run. -/
def ghost (s : Code.State) (ℓ : ℕ) : Option (ℕ × Code.Drawn × (ℕ → Option Code.Drawn)) := (s.runs ℓ).map fun r => (r.p, r.share, r.nonces)
/-- The lines after an Open, as `coreHost` sets them. -/
def openLines {b} (g : (x : Nilas.Point Bytes b) → x.Ans) (T : ℕ) (lines : List Line) (ℓ : ℕ) (request : Slice U8)
    (τ : certificate.Terms) (y : Said) : List Line :=
  match lines[ℓ]?, (termsOf (bytes request.val)).bind fun e => openOf T ((bytes request.val).drop e.2) with
  | some L, some (S, ds, salt, _) => if passed y then lines.modify ℓ fun L' =>
      { L' with kid := g (.key (fix 64 (L.rest.drop 64)) S ds salt (terms τ)) } else lines
  | _, _ => lines

theorem offer_shape {X : nilas.Ext} {domain : Fin 32 → Fin 256} {d : Code.Drawn} {lasting : Dig} {p : ℕ} {id : certificate.Identity}
    {x : Slice U8} {i : U8} {y : Said} {r : Run} (h : @offer X domain d lasting p id x i = some (y, some r)) :
    r.p = p ∧ r.share = d ∧ r.nonces = (fun _ => none) ∧ ∃ o, r.stage = .offer o := by
  unfold offer at h
  obtain ⟨grp, -, h⟩ := Option.bind_eq_some_iff.1 h
  split at h
  · cases h
  · obtain ⟨q, -, h⟩ := Option.map_eq_some_iff.1 h
    split at h <;> cases h
    exact ⟨rfl, rfl, rfl, _, rfl⟩
theorem rest_length (named h : Dig) (i : ℕ) : (rest named h (Nilas.le 1 i)).length = 129 := by
  simp [rest, Nilas.le]
theorem rest_hash (named h : Dig) (tail : Bytes) : fix 64 ((rest named h tail).drop 64) = h := by
  rw [rest, List.append_assoc, List.drop_left' (List.length_ofFn)]
  exact fix_head h tail

theorem commit_shape {X : nilas.Ext} {d : Code.Drawn} {r : Run} {u : Said × Run} (h : @commit X d r = some u) :
    u.2.p = r.p ∧ u.2.share = r.share ∧ u.2.grp = r.grp ∧ (shareOf r.stage = none → u = (none, r)) ∧
    ∀ sh ∈ shareOf r.stage, (∃ sh', shareOf u.2.stage = some sh') ∧
      (passed u.1 = true → u.2.nonces = update r.nonces sh.made.val (some d)) ∧ (passed u.1 = false → u.2.nonces = r.nonces) := by
  unfold commit at h
  split at h
  · next x e =>
    obtain ⟨y, -, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [e]
    refine ⟨?_, ?_, ?_, nofun, fun sh hsh => ?_⟩ <;> (try rcases y with ⟨_ | _, _⟩ <;> rfl)
    obtain rfl : x.share = sh := Option.some.inj hsh
    rcases y with ⟨⟨_, _⟩ | _, _⟩ <;> refine ⟨⟨_, rfl⟩, fun h => ?_, fun h => ?_⟩ <;> first | rfl | simp [keep, passed] at h
  · next x e =>
    obtain ⟨y, -, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [e]
    refine ⟨?_, ?_, ?_, nofun, fun sh hsh => ?_⟩ <;> (try rcases y with ⟨_ | _, _⟩ <;> rfl)
    obtain rfl : x.share = sh := Option.some.inj hsh
    rcases y with ⟨⟨_, _⟩ | _, _⟩ <;> refine ⟨⟨_, rfl⟩, fun h => ?_, fun h => ?_⟩ <;> first | rfl | simp [keep, passed] at h
  · next e1 e2 =>
    cases h
    refine ⟨rfl, rfl, rfl, fun _ => rfl, fun sh hsh => ?_⟩
    cases e : r.stage <;> rw [e] at hsh e1 e2 <;> first | exact (e1 _ rfl).elim | exact (e2 _ rfl).elim | cases hsh
/-- The share of a run, as the model's run holds it. -/
theorem share_facts {Y : Setting} {O : Oracles} {ps : List Party} {r : Run} {y : NoteE} {z : Nilas.Run Bytes Y.P.b} (h : RunRel O ps r y z)
    {sh : party.Share} (hsh : shareOf r.stage = some sh) : ∃ o, z.opened = some o ∧ fixed 64 sh.kid.val = o.kid ∧
      sh.made.val = z.made ∧ (y.stage = 1 ∨ y.stage = 2) := by
  have hs := h.2.2.2.2.2.1
  cases e : r.stage <;> rw [e] at hs hsh <;> cases hsh
  · obtain ⟨h0, o, ho, -, k, -⟩ := hs
    exact ⟨o, ho, k.2.2.2.2.2.2.2.1, k.2.2.2.2.2.2.2.2.2.2.2.1, .inl h0⟩
  · obtain ⟨h0, ⟨o, -, ho, -, k, -⟩, -⟩ := hs
    exact ⟨o, ho, k.2.2.2.2.2.2.2.1, k.2.2.2.2.2.2.2.2.2.2.2.1, .inr h0⟩

/-- A step of run `ℓ` that keeps its party, draws, group, and the key id and count of its share. -/
def Keeps (r r' : Run) : Prop := r'.p = r.p ∧ r'.share = r.share ∧ r'.nonces = r.nonces ∧ r'.grp = r.grp ∧
  (∀ x, r'.stage = .offer x → ∃ x', r.stage = .offer x') ∧
  ∀ sh' ∈ shareOf r'.stage, ∃ sh ∈ shareOf r.stage, fixed 64 sh'.kid.val = fixed 64 sh.kid.val ∧ sh'.made.val = sh.made.val
theorem Keeps.refl (r : Run) : Keeps r r := ⟨rfl, rfl, rfl, rfl, fun x e => ⟨x, e⟩, fun sh h => ⟨sh, h, rfl, rfl⟩⟩
theorem Keeps.gone (r : Run) : Keeps r { r with stage := .gone } := ⟨rfl, rfl, rfl, rfl, nofun, nofun⟩
theorem booked_keep {Y} {lines : List Line} {s : Code.State} (hb : Booked Y lines s) {ℓ : ℕ} {r r' : Run}
    (hr : s.runs ℓ = some r) (k : Keeps r r') : Booked Y lines { s with runs := update s.runs ℓ (some r') } := by
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := k
  have lt : ℓ < s.next := by by_contra c; exact absurd ((hb.none ℓ).2 (by omega)) (by rw [hr]; nofun)
  refine ⟨hb.length, fun j => ?_, fun j v hv => ?_⟩
  · by_cases e : j = ℓ
    · subst e; simp only [update_self, reduceCtorEq, false_iff, not_le]; exact lt
    · show update s.runs ℓ (some r') j = none ↔ s.next ≤ j
      rw [update_of_ne e, hb.none]
  · by_cases e : j = ℓ
    · subst e
      obtain rfl : r' = v := Option.some.inj ((update_self j (some r') s.runs).symm.trans hv)
      obtain ⟨L, hL, lp, lr, lh, lc, lo, lk, ln⟩ := hb.runs j r hr
      refine ⟨L, hL, lp.trans k1.symm, lr, k4 ▸ lh, lc, fun x ex => ?_, fun sh' hsh' => ?_, fun i => k3 ▸ ln i⟩
      · obtain ⟨x', ex'⟩ := k5 x ex; exact lo x' ex'
      · obtain ⟨sh, hsh, q1, q2⟩ := k6 sh' hsh'
        obtain ⟨l1, l2⟩ := lk sh hsh
        exact ⟨q1.trans l1, q2.trans l2⟩
    · exact hb.runs j v ((update_of_ne e (some r') s.runs).symm.trans hv)
theorem onRun_booked {Y} {lines : List Line} {s : Code.State} (hb : Booked Y lines s) {ℓ : ℕ} {f : Run → Option (Said × Run)}
    (hf : ∀ r, s.runs ℓ = some r → r.p ∉ s.corrupt → ∀ u ∈ f r, Keeps r u.2) :
    Booked Y lines (onRun ℓ s f).2 ∧ ghost (onRun ℓ s f).2 = ghost s ∧ (onRun ℓ s f).2.next = s.next ∧
      (onRun ℓ s f).2.parties = s.parties := by
  unfold onRun
  rcases hr : s.runs ℓ with _ | r
  · exact ⟨hb, rfl, rfl, rfl⟩
  dsimp only
  split_ifs with hc
  · exact ⟨hb, rfl, rfl, rfl⟩
  rcases hu : f r with _ | u
  · exact ⟨⟨hb.length, hb.none, hb.runs⟩, rfl, rfl, rfl⟩
  obtain k := hf r hr hc u hu
  refine ⟨booked_keep hb hr k, funext fun j => ?_, rfl, rfl⟩
  by_cases e : j = ℓ
  · subst e; simp only [ghost, update_self, hr, Option.map_some, k.1, k.2.1, k.2.2.1]
  · simp only [ghost, update_of_ne e]

theorem keeps_of_holds {Y : Setting} {O : Oracles} {L : Nilas.Committee Bytes} {r r' : Run} {z z' : Nilas.Run Bytes Y.P.b}
    (base : r'.p = r.p ∧ r'.share = r.share ∧ r'.nonces = r.nonces ∧ r'.grp = r.grp)
    (hs : ∀ sh ∈ shareOf r.stage, ∃ o, z.opened = some o ∧ HoldsShare O Y.set Y.P L sh z o)
    (hs' : ∀ sh' ∈ shareOf r'.stage, (∃ sh, shareOf r.stage = some sh) ∧ ∃ o, z'.opened = some o ∧ HoldsShare O Y.set Y.P L sh' z' o)
    (k1 : z'.made = z.made) (k2 : z'.opened = z.opened) (noff : ∀ x, r'.stage = .offer x → ∃ x', r.stage = .offer x') :
    Keeps r r' := by
  refine ⟨base.1, base.2.1, base.2.2.1, base.2.2.2, noff, fun sh' hsh' => ?_⟩
  obtain ⟨⟨sh, hsh⟩, o', ho', k'⟩ := hs' sh' hsh'
  obtain ⟨o, ho, k⟩ := hs sh hsh
  obtain rfl : o' = o := Option.some.inj (ho'.symm.trans (k2.trans ho))
  exact ⟨sh, hsh, k'.2.2.2.2.2.2.2.1.trans k.2.2.2.2.2.2.2.1.symm,
    k'.2.2.2.2.2.2.2.2.2.2.2.1.trans (k1.trans k.2.2.2.2.2.2.2.2.2.2.2.1.symm)⟩

variable {Y : Setting} (C : Calls Y) (g : Y.Table) (a : Rho × Mat) (ps : List Party)

theorem open_kid {P : Nilas.Params} {f : (x : Nilas.Point Bytes P.b) → x.Ans} {S ds salt sum τ op}
    {z z' : Nilas.Run Bytes P.b} (h : eval f (Nilas.open P S ds salt sum τ z) = some (.ok op, z')) :
    ∃ o, z'.opened = some o ∧ o.kid = f (.key z.h S ds salt τ) ∧ z'.made = z.made := by
  unfold Nilas.open at h
  simp only [eval_ite, eval_pure, eval_bind, eval_G, Option.bind_some] at h
  split_ifs at h <;> cases h
  exact ⟨_, rfl, rfl, rfl⟩
theorem sound_move (H : Claim) (ok : Y.Ok) (good : Good C g a ps) (x : Code.Move Y) {s : Code.State}
    (hs : Sound C g a ps s) : ∀ y ∈ (onCode C g a x s).support, Sound C g a ps y.2 := by
  obtain ⟨t, m, r⟩ := hs
  intro y hy
  obtain ⟨v, -, h⟩ := partner (follows H Y C g a ps x ok good s t m r) y hy
  exact ⟨_, _, h⟩

/-- A listed Offer on any seed and bytes gives a run. -/
theorem offer_made (H : Claim) (ok : Y.Ok) (good : Good C g a ps) {lines : List Line} {s : Code.State}
    (hs : Sound C g a ps s) (hb : Booked Y lines s) {p : ℕ} {x : Slice U8} {i : U8} {c : Coins} {lasting : Dig}
    {id : certificate.Identity} (hp : s.parties[p]? = some ⟨c, lasting, some id⟩) (hc : p ∉ s.corrupt)
    (hl : Listed Y (bytes x.val) i.val (bytes id.public.val)) (seed : Dig) (D : Fresh) (named : Dig) :
    ∃ y v, @offer (C.X (drawing (C.O g a) seed D)) (C.O g a).domain (seed, D) lasting p id x i = some (some (.Ok y), some v) ∧
      v.p = p ∧ v.share = (seed, D) ∧ v.nonces = (fun _ => none) ∧
      Sound C g a ps { s with runs := update s.runs s.next (some v), next := s.next + 1 } ∧
      Booked Y (lines ++ [⟨p, rest named (g (.list (listOf (bytes x.val)).1)) (Nilas.le 1 i.val), 0, []⟩])
        { s with runs := update s.runs s.next (some v), next := s.next + 1 } := by
  obtain ⟨t, m, r⟩ := hs
  have hx : ps[p]? = some ⟨c, lasting, some id⟩ := r.parties ▸ hp
  obtain ⟨v, w, e1, e2, -, h⟩ := offer_step C g a ps H ok hl ⟨_, hx, rfl⟩ seed lasting D
  obtain ⟨hv1, hv2, hv3, o, hv4⟩ := offer_shape e1
  have rr := h _ (Equiv.swap_apply_left (invFun Y.shareFrom (Y.shareFrom D)) D)
  obtain ⟨⟨wp, wL, -⟩, -⟩ := offer_fields e2
  have hg : GroupIs (C.O g a) v.grp Y.P (listOf (bytes x.val)).1 Y.set := wL ▸ rr.2.2.1
  refine ⟨_, v, e1, hv1, hv2, hv3, ⟨{ t with runs := update t.runs t.next (some ⟨p, 0, 0, fun _ => none,
    (seed, Equiv.swap (invFun Y.shareFrom (Y.shareFrom D)) D), fun _ => none, []⟩), next := t.next + 1 },
    { m with runs := update m.runs m.next (some w.1), next := m.next + 1 }, r.sound, r.keys, r.corrupt, r.noted, congrArg (· + 1) r.next,
    congrArg (· + 1) r.counted, r.log, ?_, r.parties, r.coins⟩, ⟨by simp [hb.length], fun ℓ => ?_, fun ℓ r' hr' => ?_⟩⟩
  · have := (r.update m.next rr).runs
    simpa only [r.next, r.counted] using this
  · by_cases e : ℓ = s.next
    · subst e; simp
    · show update s.runs s.next (some v) ℓ = none ↔ s.next + 1 ≤ ℓ
      rw [update_of_ne e, hb.none]; omega
  · by_cases e : ℓ = s.next
    · subst e
      obtain rfl : v = r' := Option.some.inj ((update_self s.next (some v) s.runs).symm.trans hr')
      refine ⟨_, by rw [← hb.length, List.getElem?_concat_length]; rfl, hv1.symm, rest_length .., ?_, Nat.zero_le _,
        fun _ _ => rfl, fun y hy => ?_, fun j => ?_⟩
      · rw [rest_hash, hg.2.2.2.2.2.2.2.2.1]
        exact (C.tables g a (.list _) ⟨hg.1, hg.2.2.2.2.1⟩).symm
      · rw [hv4] at hy; cases hy
      · simp [hv3]

    · replace hr' : s.runs ℓ = some r' := (update_of_ne e (some v) s.runs).symm.trans hr'
      obtain ⟨L, hL, rest⟩ := hb.runs ℓ r' hr'
      have lt : ℓ < lines.length := by
        rw [hb.length]; by_contra c; exact absurd ((hb.none ℓ).2 (by omega)) (by rw [hr']; nofun)
      exact ⟨L, by rw [List.getElem?_append_left lt]; exact hL, rest⟩

/-- Where `Live` holds, Commit on any seed and bytes gives a nonce, noted at the count of the run's nonces. -/
theorem commit_live (H : Claim) (ok : Y.Ok) (good : Good C g a ps) {lines : List Line} {s : Code.State}
    (hs : Sound C g a ps s) (hb : Booked Y lines s) {ℓ : ℕ} (hl : Live Y s ℓ) (seed : Dig) (D : Fresh) (named : Dig) :
    let y := onRun ℓ s (@commit (C.X (drawing (C.O g a) seed D)) (seed, D))
    passed y.1 ∧ Sound C g a ps y.2 ∧ Booked Y (lines.modify ℓ fun L => { L with seeds := L.seeds ++ [named] }) y.2 ∧
    ∃ L ∈ lines[ℓ]?, ∃ r r', s.runs ℓ = some r ∧ y.2 = { s with runs := update s.runs ℓ (some r') } ∧ r'.p = r.p ∧
      r'.share = r.share ∧ r'.nonces = update r.nonces L.seeds.length (some (seed, D)) := by
  intro y
  obtain ⟨t, m, rel⟩ := hs
  obtain ⟨r, hr, hcorr, sh, hsh, hmade⟩ := hl
  have hrr := rel.runs ℓ
  rw [hr] at hrr
  rcases et : t.runs ℓ with _ | nt <;> rcases em : m.runs ℓ with _ | z <;> rw [et, em] at hrr <;> try exact hrr.elim
  have h : RunRel (C.O g a) ps r nt z := hrr
  obtain ⟨o, ho, hk, hm, hst⟩ := share_facts h hsh
  obtain ⟨u, v, e1, e2, k⟩ := commit_step C g a ps H ok h hst seed D
  obtain ⟨w, c, rfl⟩ : ∃ w c, v = (.ok w,
      { z with nonces := update z.nonces z.made (some ⟨(Y.nonceFrom D).1, (Y.nonceFrom D).2, c, none⟩), made := z.made + 1 }) := by
    rcases commit_cases a e2 with h' | ⟨e, rfl⟩
    · exact h'
    · exfalso
      have hlt : z.made < Y.P.cap := hm ▸ hmade
      simp only [Nilas.commit, ho, if_pos hlt, eval_bind, eval_G, eval_pure, Option.bind_some] at e2
      cases e2
  obtain ⟨k1, k2⟩ := k _ (Equiv.swap_apply_left _ _)
  obtain ⟨sp, ss, sg, -, shape⟩ := commit_shape e1
  obtain ⟨⟨sh', hsh'⟩, hn, -⟩ := shape sh hsh
  have pu : passed u.1 = true := by rw [k1]; rfl
  replace hr : s.runs ℓ = some r := hr
  have hy : y = (u.1, { s with runs := update s.runs ℓ (some u.2) }) := by simp only [y, onRun, hr, if_neg hcorr, e1]
  obtain ⟨L, hL, lp, lr, lh, lc, lo, lk, ln⟩ := hb.runs ℓ r hr
  obtain ⟨k3, k4⟩ := lk sh hsh
  obtain ⟨o', ho', hk', hm', -⟩ := share_facts k2 hsh'
  obtain rfl : o' = o := Option.some.inj (ho'.symm.trans ho)
  have lt : ℓ < lines.length := by
    rw [hb.length]; by_contra c; exact absurd ((hb.none ℓ).2 (by omega)) (by rw [hr]; nofun)
  rw [hy]
  refine ⟨pu, ⟨_, _, rel.update ℓ k2⟩, ⟨by rw [List.length_modify, hb.length], fun j => ?_, fun j r' hr' => ?_⟩,
    L, hL, r, u.2, hr, rfl, sp, ss, k4 ▸ hn pu⟩
  · by_cases e : j = ℓ
    · subst e; simp only [update_self, reduceCtorEq, false_iff, not_le]; rw [← hb.length]; exact lt
    · show update s.runs ℓ (some u.2) j = none ↔ s.next ≤ j
      rw [update_of_ne e, hb.none]
  · by_cases e : j = ℓ
    · subst e
      obtain rfl : u.2 = r' := Option.some.inj ((update_self j (some u.2) s.runs).symm.trans hr')
      refine ⟨{ L with seeds := L.seeds ++ [named] }, by rw [List.getElem?_modify_eq, hL]; rfl, lp.trans sp.symm, lr, sg ▸ lh,
        by simp only [List.length_append, List.length_singleton]; rw [← k4]; exact hmade, fun x e => ?_, fun x hx => ?_, fun i => ?_⟩
      · rw [e] at hsh'; cases hsh'
      · rw [hsh'] at hx; cases hx
        refine ⟨hk'.trans (hk.symm.trans k3), ?_⟩
        simp only [List.length_append, List.length_singleton]; rw [hm', ← k4, hm]
      · rw [hn pu]
        by_cases ei : i = sh.made.val
        · subst ei; simp [update_self, ← k4]
        · rw [update_of_ne ei, ln i, ← k4]; simp only [List.length_append, List.length_singleton]; omega
    · replace hr' : s.runs j = some r' := (update_of_ne e (some u.2) s.runs).symm.trans hr'
      obtain ⟨L', hL', rest⟩ := hb.runs j r' hr'
      exact ⟨L', by rw [List.getElem?_modify_ne _ _ (Ne.symm e)]; exact hL', rest⟩

/-- Elsewhere Commit gives none, and the draws stay. -/
theorem commit_dead (H : Claim) (ok : Y.Ok) (good : Good C g a ps) {lines : List Line} {s : Code.State}
    (hs : Sound C g a ps s) (hb : Booked Y lines s) {ℓ : ℕ} (hl : ¬ Live Y s ℓ) (seed : Dig) (D : Fresh) :
    let y := onRun ℓ s (@commit (C.X (drawing (C.O g a) seed D)) (seed, D))
    passed y.1 = false ∧ Sound C g a ps y.2 ∧ Booked Y lines y.2 ∧ ghost y.2 = ghost s ∧ y.2.next = s.next ∧
      y.2.parties = s.parties ∧ y.2.corrupt = s.corrupt := by
  intro y
  obtain ⟨t, m, rel⟩ := hs
  have same : y = (none, s) → passed y.1 = false ∧ Sound C g a ps y.2 ∧ Booked Y lines y.2 ∧ ghost y.2 = ghost s ∧
      y.2.next = s.next ∧ y.2.parties = s.parties ∧ y.2.corrupt = s.corrupt := fun e => by
    rw [e]; exact ⟨rfl, ⟨t, m, rel⟩, hb, rfl, rfl, rfl, rfl⟩
  rcases hr : s.runs ℓ with _ | r
  · exact same (by simp only [y, onRun, hr])
  by_cases hcorr : r.p ∈ s.corrupt
  · exact same (by simp only [y, onRun, hr, if_pos hcorr])
  rcases hsh : shareOf r.stage with _ | sh
  · refine same ?_
    have e1 : @commit (C.X (drawing (C.O g a) seed D)) (seed, D) r = some (none, r) := by
      unfold commit; split <;> (try rfl) <;> rename_i e <;> rw [e] at hsh <;> cases hsh
    simp only [y, onRun, hr, if_neg hcorr, e1]
    rw [← hr, update_eq_self]
  have hmade : ¬ sh.made.val < Y.row.cap := fun c => hl ⟨r, hr, hcorr, sh, hsh, c⟩
  have hrr := rel.runs ℓ
  rw [hr] at hrr
  rcases et : t.runs ℓ with _ | nt <;> rcases em : m.runs ℓ with _ | z <;> rw [et, em] at hrr <;> try exact hrr.elim
  have h : RunRel (C.O g a) ps r nt z := hrr
  obtain ⟨o, ho, hk, hm, hst⟩ := share_facts h hsh
  obtain ⟨u, v, e1, e2, k⟩ := commit_step C g a ps H ok h hst seed D
  obtain ⟨e, rfl⟩ : ∃ e, v = (.error e, z) := by
    rcases commit_cases a e2 with ⟨w, c, rfl⟩ | h'
    · exfalso
      have hge : ¬ z.made < Y.P.cap := hm ▸ hmade
      simp only [Nilas.commit, ho, if_neg hge, eval_pure] at e2
      cases e2
    · exact h'
  obtain ⟨k1, k2⟩ := k _ (Equiv.swap_apply_left _ _)
  obtain ⟨sp, ss, sg, -, shape⟩ := commit_shape e1
  obtain ⟨⟨sh', hsh'⟩, -, hn⟩ := shape sh hsh
  have pu : passed u.1 = false := by rw [k1]; rfl
  have hy : y = (u.1, { s with runs := update s.runs ℓ (some u.2) }) := by simp only [y, onRun, hr, if_neg hcorr, e1]
  obtain ⟨L, hL, lp, lr, lh, lc, lo, lk, ln⟩ := hb.runs ℓ r hr
  obtain ⟨k3, k4⟩ := lk sh hsh
  obtain ⟨o', ho', hk', hm', -⟩ := share_facts k2 hsh'
  obtain rfl : o' = o := Option.some.inj (ho'.symm.trans ho)
  have lt : ℓ < s.next := by by_contra c; exact absurd ((hb.none ℓ).2 (by omega)) (by rw [hr]; nofun)
  rw [hy]
  refine ⟨pu, ⟨_, _, rel.left em k2⟩, ⟨hb.length, fun j => ?_, fun j r' hr' => ?_⟩, funext fun j => ?_, rfl, rfl, rfl⟩
  · by_cases e : j = ℓ
    · subst e; simp only [update_self, reduceCtorEq, false_iff, not_le]; exact lt
    · show update s.runs ℓ (some u.2) j = none ↔ s.next ≤ j
      rw [update_of_ne e, hb.none]
  · by_cases e : j = ℓ
    · subst e
      obtain rfl : u.2 = r' := Option.some.inj ((update_self j (some u.2) s.runs).symm.trans hr')
      refine ⟨L, hL, lp.trans sp.symm, lr, sg ▸ lh, lc, fun x e => ?_, fun x hx => ?_, fun i => ?_⟩
      · rw [e] at hsh'; cases hsh'
      · rw [hsh'] at hx; cases hx
        exact ⟨hk'.trans (hk.symm.trans k3), by rw [hm', ← hm, k4]⟩
      · rw [hn pu]; exact ln i
    · replace hr' : s.runs j = some r' := (update_of_ne e (some u.2) s.runs).symm.trans hr'
      exact hb.runs j r' hr'
  · by_cases e : j = ℓ
    · subst e; simp only [ghost, update_self, hr, Option.map_some, sp, ss, hn pu]
    · simp only [ghost, update_of_ne e]

/-- Open keeps the lines as the core sets them, and the draws. -/
theorem open_booked (H : Claim) (ok : Y.Ok) (good : Good C g a ps) {lines : List Line} {s : Code.State}
    (hs : Sound C g a ps s) (hb : Booked Y lines s) (ℓ : ℕ) (request : Slice U8) (τ : certificate.Terms) :
    ∀ y ∈ (onCode C g a (.open ℓ request τ) s).support,
      Booked Y (openLines g Y.T lines ℓ request τ y.1) y.2 ∧ ghost y.2 = ghost s ∧ y.2.next = s.next ∧
        y.2.parties = s.parties ∧ y.2.corrupt = s.corrupt := by
  obtain ⟨t, m, rel⟩ := hs
  intro y hy
  have e0 : onCode C g a (.open ℓ request τ) s =
      PMF.pure (if Short request then onRun ℓ s (@«open» (C.X (C.O g a)) request τ) else (none, s)) := rfl
  rw [e0, PMF.mem_support_pure_iff] at hy; subst hy
  have keep : ∀ q : Said, passed q = false → openLines g Y.T lines ℓ request τ q = lines := fun q hq => by
    unfold openLines; split
    · rw [if_neg (by rw [hq]; exact Bool.false_ne_true)]
    · rfl
  split_ifs with sh
  swap
  · rw [keep none rfl]; exact ⟨hb, rfl, rfl, rfl, rfl⟩
  unfold onRun
  rcases hr : s.runs ℓ with _ | r
  · dsimp only; rw [keep none rfl]; exact ⟨hb, rfl, rfl, rfl, rfl⟩
  dsimp only
  split_ifs with hc
  · rw [keep none rfl]; exact ⟨hb, rfl, rfl, rfl, rfl⟩
  have hrr := rel.runs ℓ
  rw [hr] at hrr
  rcases et : t.runs ℓ with _ | nt <;> rcases em : m.runs ℓ with _ | z <;> rw [et, em] at hrr <;> try exact hrr.elim
  obtain ⟨h1, h2, hg, -, h3, hs, hh⟩ := (hrr : RunRel (C.O g a) ps r nt z)
  have ghosted : ∀ r' : Run, r'.p = r.p → r'.share = r.share → r'.nonces = r.nonces →
      ghost { s with runs := update s.runs ℓ (some r') } = ghost s := fun r' k1 k2 k3 =>
    funext fun j => by
      by_cases e : j = ℓ
      · subst e; simp only [ghost, update_self, hr, Option.map_some, k1, k2, k3]
      · simp only [ghost, update_of_ne e]
  cases e : r.stage
  case offer w =>
    rw [e] at hs; obtain ⟨-, ho⟩ := hs
    have big : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
    obtain ⟨res, er, post⟩ := spec_imp_exists (((H.2.2.2.2.2.2 (C.O g a)).2.2.2.2 Y.set Y.P z.L).2.1 (C.X (C.O g a)) r.grp w z
      request τ (C.runs g a).1 hg ho (by unfold Short at sh; omega))
    rcases res with ⟨w', reply⟩ | k
    · rw [show @«open» (C.X (C.O g a)) request τ r = some (some (.Ok (bytes reply.val)), { r with stage := .opened w' }) by
        simp only [«open», e, value_ok er, Option.map_some]]
      dsimp only
      obtain ⟨L, hL, lp, lr, lh, lc, lo, lk, ln⟩ := hb.runs ℓ r hr
      revert post
      rcases eτ : termsOf (bytes request.val) with _ | ⟨τ', n⟩
      · nofun
      dsimp only
      split_ifs
      · nofun
      rcases eo : openOf Y.T ((bytes request.val).drop n) with _ | ⟨S, ds, salt, sum⟩
      · nofun
      dsimp only
      rcases ev : eval (ans (C.O g a) Y.set Y.P.b) (Nilas.open Y.P S ds salt sum (terms τ) z) with _ | ⟨v, z'⟩
      · nofun
      rcases v with k' | op
      · nofun
      rintro ⟨⟨o, ho', -, hsh, -⟩, -, -⟩
      have ev' := on_tables a C g (within_open _ hg.1.2.2.1 (by simp only [terms]; scalar_tac) (by simp only [terms]; scalar_tac)
        (by have := hg.1; have := hg.2.2.2.2.2.2.2.2.2.1; unfold Nilas.Committee.Ok at *; omega)) ev
      obtain ⟨o', ho'', hkid, hmade⟩ := open_kid (P := Y.P) (f := g) ev'
      obtain rfl : o' = o := Option.some.inj (ho''.symm.trans ho')
      have hh' : z.h = fix 64 (L.rest.drop 64) := by
        rw [lh, hg.2.2.2.2.2.2.2.2.1]; exact ho.1.2.1
      have lines' : openLines g Y.T lines ℓ request τ (some (.Ok (bytes reply.val))) =
          lines.modify ℓ fun L' => { L' with kid := g (.key (fix 64 (L.rest.drop 64)) S ds salt (terms τ)) } := by
        simp only [openLines, eτ, Option.bind_some, eo, passed, if_true]
        rw [show lines[ℓ]? = some L from hL]
      rw [lines']
      have lt : ℓ < s.next := by by_contra c; exact absurd ((hb.none ℓ).2 (by omega)) (by rw [hr]; nofun)
      refine ⟨⟨by rw [List.length_modify, hb.length], fun j => ?_, fun j r' hr' => ?_⟩,
        ghosted _ rfl rfl rfl, rfl, rfl, rfl⟩
      · by_cases e : j = ℓ
        · subst e; simp only [update_self, reduceCtorEq, false_iff, not_le]; exact lt
        · show update s.runs ℓ (some _) j = none ↔ s.next ≤ j
          rw [update_of_ne e, hb.none]
      · by_cases e : j = ℓ
        · subst e
          obtain rfl := Option.some.inj ((update_self j _ s.runs).symm.trans hr')
          refine ⟨{ L with kid := g (.key (fix 64 (L.rest.drop 64)) S ds salt (terms τ)) },
            by rw [List.getElem?_modify_eq, show lines[j]? = some L from hL]; rfl, lp, lr, lh, lc, nofun, fun x hx => ?_, ln⟩
          cases hx
          refine ⟨hsh.2.2.2.2.2.2.2.1.trans (hkid.trans (by rw [hh'])), ?_⟩
          rw [hsh.2.2.2.2.2.2.2.2.2.2.2.1, hmade, lo w (by rw [e])]
          exact ho.2.2.2.2.2.2.2.2.2.1
        · exact ⟨_, by rw [List.getElem?_modify_ne _ _ (Ne.symm e)]; exact (hb.runs j r' ((update_of_ne e _ s.runs).symm.trans hr')).choose_spec.1,
            (hb.runs j r' ((update_of_ne e _ s.runs).symm.trans hr')).choose_spec.2⟩
    · rw [show @«open» (C.X (C.O g a)) request τ r = some (some (.Err k), { r with stage := .gone }) by
        simp only [«open», e, value_ok er, Option.map_some]]
      dsimp only
      rw [keep _ rfl]
      exact ⟨booked_keep hb hr (Keeps.gone r), ghosted _ rfl rfl rfl, rfl, rfl, rfl⟩
  all_goals
    rw [show @«open» (C.X (C.O g a)) request τ r = some (none, r) by simp only [«open», e]]
    dsimp only
    rw [keep none rfl]
    exact ⟨booked_keep hb hr (Keeps.refl r), ghosted _ rfl rfl rfl, rfl, rfl, rfl⟩

/-- The moves that neither open nor draw keep the lines and the draws. -/
def Move.Plain : Code.Move Y → Prop
  | .point _ | .finish .. | .reveal .. | .answer .. | .other .. | .corrupt _ => True
  | _ => False
theorem mem_fixed_sample {Q α β : Type} {R : Q → Type} (f : (x : Q) → R x) (p : PMF β) (k : β → Prog Q R α) {y : α}
    (h : y ∈ (Common.fixed f (sample p >>= k)).support) : ∃ b, y ∈ (Common.fixed f (k b)).support := by
  have e : Common.fixed f (sample p >>= k) = p.bind fun b => Common.fixed f (k b) := by
    show Common.fixed f (Prog.draw p fun b => Prog.bind (Prog.ret b) k) = _
    rfl
  rw [e, PMF.mem_support_bind_iff] at h
  obtain ⟨b, -, h⟩ := h
  exact ⟨b, h⟩
theorem mem_fixed_pure {Q α : Type} {R : Q → Type} (f : (x : Q) → R x) {x y : α}
    (h : y ∈ (Common.fixed f (pure x : Prog Q R α)).support) : y = x := (PMF.mem_support_pure_iff _ _).1 h
theorem ghost_congr {s s' : Code.State} (e : s'.runs = s.runs) : ghost s' = ghost s := by
  unfold ghost; rw [e]
theorem booked_congr {lines : List Line} {s s' : Code.State} (hb : Booked Y lines s) (e1 : s'.runs = s.runs)
    (e2 : s'.next = s.next) : Booked Y lines s' :=
  ⟨e2 ▸ hb.length, fun j => by rw [e1, e2]; exact hb.none j, fun j => by rw [e1]; exact hb.runs j⟩
theorem match_coins (q : Said × Code.State) (o : Option Run) (rnd : Coins) :
    let y := match q, o with
      | (some (core.result.Result.Ok σ), s'), some r => (some (core.result.Result.Ok σ), { s' with coins := (r.p, rnd) :: s'.coins })
      | y, _ => y
    y.2.runs = q.2.runs ∧ y.2.next = q.2.next ∧ y.2.parties = q.2.parties := by
  rcases q with ⟨_ | ⟨σ | e⟩, s'⟩ <;> rcases o <;> exact ⟨rfl, rfl, rfl⟩
theorem match_log (q : Said × Code.State) (o : Option Run) (l : Bytes) :
    let y := match q, o with
      | (some (core.result.Result.Ok v), s'), some r => (some (core.result.Result.Ok v), { s' with log := (r.p, r.vouch, l) :: s'.log })
      | y, _ => y
    y.2.runs = q.2.runs ∧ y.2.next = q.2.next ∧ y.2.parties = q.2.parties := by
  rcases q with ⟨_ | ⟨σ | e⟩, s'⟩ <;> rcases o <;> exact ⟨rfl, rfl, rfl⟩
theorem plain_booked (H : Claim) (ok : Y.Ok) (good : Good C g a ps) {lines : List Line} {s : Code.State}
    (hs : Sound C g a ps s) (hb : Booked Y lines s) (x : Code.Move Y) (hx : Move.Plain x) :
    ∀ y ∈ (onCode C g a x s).support, Booked Y lines y.2 ∧ ghost y.2 = ghost s ∧ y.2.next = s.next ∧
      y.2.parties = s.parties := by
  obtain ⟨t, m, rel⟩ := hs
  have hrun : ∀ ℓ r, s.runs ℓ = some r → ∃ nt z, RunRel (C.O g a) ps r nt z := fun ℓ r hr => by
    have hrr := rel.runs ℓ; rw [hr] at hrr
    rcases et : t.runs ℓ with _ | nt <;> rcases em : m.runs ℓ with _ | z <;> rw [et, em] at hrr <;> try exact hrr.elim
    exact ⟨nt, z, hrr⟩
  have same : ∀ s' : Code.State, s'.runs = s.runs → s'.next = s.next → s'.parties = s.parties →
      Booked Y lines s' ∧ ghost s' = ghost s ∧ s'.next = s.next ∧ s'.parties = s.parties := fun s' e1 e2 e3 =>
    ⟨⟨e2 ▸ hb.length, fun j => by rw [e1, e2]; exact hb.none j, fun j => by rw [e1]; exact hb.runs j⟩,
      funext fun j => by simp only [ghost, e1], e2, e3⟩
  intro y hy
  cases x with
  | point z =>
    have e : onCode C g a (.point z) s = PMF.pure (g z, s) := rfl
    rw [e, PMF.mem_support_pure_iff] at hy; subst hy; exact same s rfl rfl rfl
  | corrupt p =>
    have e : onCode C g a (.corrupt p) s = PMF.pure (match s.parties[p]? with
      | some x => (some (x.kept, coinsOf p s.coins, (List.range s.next).filterMap fun ℓ =>
          ((s.runs ℓ).filter (·.p = p)).map fun r => (r.share, r.nonces)), { s with corrupt := p :: s.corrupt })
      | none => (none, s)) := rfl
    rw [e, PMF.mem_support_pure_iff] at hy; subst hy
    split <;> exact same _ rfl rfl rfl
  | other p ctx M =>
    simp only [onCode, Code.host] at hy
    split at hy
    · split at hy
      · obtain ⟨rnd, hy⟩ := mem_fixed_sample g _ _ hy
        obtain rfl := mem_fixed_pure g hy
        split <;> exact same _ rfl rfl rfl
      · obtain rfl := mem_fixed_pure g hy; exact same s rfl rfl rfl
    · obtain rfl := mem_fixed_pure g hy; exact same s rfl rfl rfl
  | finish ℓ request =>
    simp only [onCode, Code.host] at hy
    obtain ⟨rnd, hy⟩ := mem_fixed_sample g _ _ hy
    obtain rfl := mem_fixed_pure g hy
    have k := onRun_booked hb (ℓ := ℓ) (f := @finish (C.X (C.O g a)) request rnd) fun r hr _ u hu => by
      obtain ⟨nt, z, h1, h2, hg, -, h3, hs, hh⟩ := hrun ℓ r hr
      unfold finish at hu
      split at hu
      · next w e =>
        rw [e] at hs; obtain ⟨-, ho⟩ := hs
        obtain ⟨o, ho', -, hsh, -⟩ := id ho
        obtain ⟨res, er, post⟩ := spec_imp_exists (((H.2.2.2.2.2.2 (C.O g a)).2.2.2.2 Y.set Y.P z.L).2.2.2.1 (C.X (C.O g a))
          r.grp w z request (C.runs g a).1 hg ho)
        rw [value_ok er] at hu
        rcases res with ⟨w', st⟩ | k
        · obtain ⟨v, -, rfl⟩ := Option.map_eq_some_iff.1 hu
          revert post
          rcases openingsOf Y.T (bytes request.val) with _ | ops
          · nofun
          dsimp only
          rcases ev : eval (ans (C.O g a) Y.set Y.P.b) (Nilas.finish Y.P (aOf (C.O g a)) ops z) with _ | ⟨v', z'⟩
          · nofun
          rcases v' with k' | mm
          · nofun
          rintro ⟨p1, -, -, -⟩
          obtain ⟨⟨-, -, k1, k2, -, -⟩, -⟩ := frame_finish ev
          obtain ⟨o', t', ho'', -, hsh', -⟩ := p1
          exact keeps_of_holds (r := r) ⟨rfl, rfl, rfl, rfl⟩ (fun sh hs => by rw [e] at hs; cases hs; exact ⟨o, ho', hsh⟩)
            (fun sh hs => by cases hs; exact ⟨⟨_, by rw [e]; rfl⟩, o', ho'', hsh'⟩) k1 k2 nofun
        · cases hu; exact Keeps.gone r
      · cases hu; exact Keeps.refl r
    obtain ⟨q1, q2, q3⟩ := match_coins (onRun ℓ s (@finish (C.X (C.O g a)) request rnd)) (s.runs ℓ) rnd
    exact ⟨booked_congr k.1 q1 q2, (ghost_congr q1).trans k.2.1, q2.trans k.2.2.1,
      q3.trans k.2.2.2⟩
  | reveal ℓ n request ctx M =>
    simp only [onCode, Code.host] at hy
    obtain rfl := mem_fixed_pure g hy
    have k := onRun_booked hb (ℓ := ℓ) (f := @reveal (C.X (C.O g a)) n request ctx M) fun r hr _ u hu => by
      obtain ⟨nt, z, h1, h2, hg, -, h3, hs, hh⟩ := hrun ℓ r hr
      unfold reveal at hu
      split at hu
      · next w c e e' =>
        rw [e] at hs
        have hn := hh n
        rw [e'] at hn
        obtain ⟨-, o, ho, u', hu', hbn⟩ := hn
        obtain ⟨o', k', ho', -, hsh, -⟩ := id hs.2.1
        cases ho.symm.trans ho'
        obtain ⟨⟨res, w'⟩, er, -, post⟩ := spec_imp_exists (((H.2.2.2.2.2.2 (C.O g a)).2.2.2.2 Y.set Y.P z.L).2.2.2.2.2.1
          (C.X (C.O g a)) r.grp w z c n u' o request ctx M (C.runs g a).1 hg hs.2.1 ho hu' (hsh.2.2.2.2.2.1 ▸ hbn))
        rw [value_ok er] at hu
        have held : ∃ z'', HoldsSigner (C.O g a) Y.set Y.P z.L w' z'' ∧ z''.made = z.made ∧ z''.opened = z.opened := by
          revert post
          rcases revealOf Y.T Y.row.b (bytes request.val) with _ | ⟨salt, ds, sum, ctx', M'⟩
          · rintro ⟨-, p⟩; exact ⟨z, p, rfl, rfl⟩
          dsimp only
          split_ifs
          · rintro ⟨-, p⟩; exact ⟨z, p, rfl, rfl⟩
          rcases ev : eval (ans (C.O g a) Y.set Y.P.b) (Nilas.reveal Y.P (aOf (C.O g a)) n salt ds sum (bytes ctx.val) (bytes M.val) z)
            with _ | ⟨v, z'⟩
          · nofun
          obtain ⟨⟨⟨-, -, k1, k2, -, -⟩, -⟩, -⟩ := frame_reveal ev
          rcases v with k | op <;> rcases res with ⟨bd, reply⟩ | k'' <;> intro p <;> first | exact p.elim | exact ⟨z', p.1, k1, k2⟩ | exact ⟨z', p.2, k1, k2⟩
        obtain ⟨z'', hz, k1, k2⟩ := held
        obtain ⟨o'', t'', ho'', -, hsh', -⟩ := hz
        have kk := keeps_of_holds (r := r) (r' := { r with stage := .signer w' }) ⟨rfl, rfl, rfl, rfl⟩
          (fun sh hs => by rw [e] at hs; cases hs; exact ⟨o, ho', hsh⟩)
          (fun sh hs => by cases hs; exact ⟨⟨_, by rw [e]; rfl⟩, o'', ho'', hsh'⟩) k1 k2 nofun
        simp only [Option.map_some, Option.mem_def, Option.some.injEq] at hu; subst hu
        rcases res with ⟨bd, reply⟩ | k <;> exact ⟨kk.1, kk.2.1, kk.2.2.1, kk.2.2.2.1, kk.2.2.2.2.1, kk.2.2.2.2.2⟩
      · cases hu; exact Keeps.refl r
    obtain ⟨q1, q2, q3⟩ := match_log (onRun ℓ s (@reveal (C.X (C.O g a)) n request ctx M)) (s.runs ℓ)
      (Nilas.formatted (bytes ctx.val) (bytes M.val))
    exact ⟨booked_congr k.1 q1 q2, (ghost_congr q1).trans k.2.1, q2.trans k.2.2.1,
      q3.trans k.2.2.2⟩
  | answer ℓ n request =>
    simp only [onCode, Code.host] at hy
    obtain rfl := mem_fixed_pure g hy
    exact onRun_booked hb (ℓ := ℓ) (f := @answer (C.X (C.O g a)) n request) fun r hr _ u hu => by
      obtain ⟨nt, z, h1, h2, hg, -, h3, hs, hh⟩ := hrun ℓ r hr
      unfold answer at hu
      split at hu
      · next w b e e' =>
        rw [e] at hs
        have hn := hh n
        rw [e'] at hn
        obtain ⟨-, o, ho, u', hu', hbn⟩ := hn
        obtain ⟨o', k', ho', -, hsh, -⟩ := id hs.2.1
        cases ho.symm.trans ho'
        obtain ⟨⟨res, w'⟩, er, -, post⟩ := spec_imp_exists (((H.2.2.2.2.2.2 (C.O g a)).2.2.2.2 Y.set Y.P z.L).2.2.2.2.2.2.1
          (C.X (C.O g a)) r.grp w z b n u' o request (C.runs g a).1 hg hs.2.1 ho hu' (hsh.2.2.2.2.2.1 ▸ hbn))
        rw [value_ok er] at hu
        have held : ∃ z'', HoldsSigner (C.O g a) Y.set Y.P z.L w' z'' ∧ z''.made = z.made ∧ z''.opened = z.opened := by
          revert post
          rcases openingsOf Y.T (bytes request.val) with _ | ops
          · rintro ⟨-, p⟩; exact ⟨z, p, rfl, rfl⟩
          dsimp only
          rcases ev : eval (ans (C.O g a) Y.set Y.P.b) (Nilas.answer Y.P (aOf (C.O g a)) n ops z) with _ | ⟨v, z'⟩
          · nofun
          obtain ⟨⟨⟨-, -, k1, k2, -, -⟩, -⟩, -⟩ := frame_answer ev
          rcases v with k | zz <;> rcases res with reply | k'' <;> intro p <;>
            first | exact p.elim | exact ⟨z', p.1, k1, k2⟩ | exact ⟨z', p.2, k1, k2⟩
        obtain ⟨z'', hz, k1, k2⟩ := held
        obtain ⟨o'', t'', ho'', -, hsh', -⟩ := hz
        have kk := keeps_of_holds (r := r) (r' := { r with stage := .signer w' }) ⟨rfl, rfl, rfl, rfl⟩
          (fun sh hs => by rw [e] at hs; cases hs; exact ⟨o, ho', hsh⟩)
          (fun sh hs => by cases hs; exact ⟨⟨_, by rw [e]; rfl⟩, o'', ho'', hsh'⟩) k1 k2 nofun
        simp only [Option.map_some, Option.mem_def, Option.some.injEq] at hu; subst hu
        exact ⟨kk.1, kk.2.1, kk.2.2.1, kk.2.2.2.1, kk.2.2.2.2.1, kk.2.2.2.2.2⟩
      · cases hu; exact Keeps.refl r
  | offer => exact hx.elim
  | «open» => exact hx.elim
  | commit => exact hx.elim
end Refine.Nilas.Seeded
