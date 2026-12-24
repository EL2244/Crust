import Gyre.Records.Quantum.Proof.FollowAlgebra
import Gyre.Records.Quantum.Proof.FollowMove
/-! # Follows: the move deal -/
noncomputable section
namespace Gyre.Records.Typed.Lifted
open Common Gyre.Circuit Classical Finset Prog
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick dealt)
open Gyre.Keyed (Key Nil closed Digest Long spread start)
open Gyre.Keyed.Typed (flat embed opens)
open Gyre.Keyed.Typed.Lifted (block inlay)
open Gyre.Engine (Valid leaves_bind_all)
open scoped BigOperators ENNReal
variable {p : Setup} {π : Primitives} {α β : Type}

theorem set_cases {A : Type} {l : List A} {a x} {n m : ℕ} (h : (l.set n a)[m]? = some x) : m = n ∧ x = a ∨ m ≠ n ∧ l[m]? = some x := by
  by_cases e : n = m
  · subst e; rw [List.getElem?_set_self'] at h
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 h; exact .inl ⟨rfl, rfl⟩
  · exact .inr ⟨Ne.symm e, by rwa [List.getElem?_set_ne e] at h⟩
theorem set_self {A : Type} {l : List A} {a x} {n : ℕ} (h : l[n]? = some x) : (l.set n a)[n]? = some a :=
  List.getElem?_set_self (List.getElem?_eq_some_iff.1 h).1
theorem both_set {A B : Type} {P : A → B → Prop} {l l'} (h : List.Forall₂ P l l') (n : ℕ) {a b} (e : P a b) : List.Forall₂ P (l.set n a) (l'.set n b) := by
  induction h generalizing n with
  | nil => exact .nil
  | cons h t ih => cases n; exacts [.cons e t, .cons h (ih _)]
theorem trim_trim {A : Type} [Zero A] (r : ℕ) (v : Rows p A) : trim r (trim r v) = trim r v := by
  funext t; simp only [trim]; split <;> rfl
theorem gaps_gaps (r) (c : Committee p) (M j) (u : Party p → Rows p Fq) : gaps r c M j (gaps r c M j u) = gaps r c M j u := by
  funext l; simp only [gaps]; split; exacts [rfl, trim_trim ..]
variable {T : Table p π} {z : Seeds p.N π} {ω : Late.Draws (kinds p π)} {u : Mem p π × Log p π} {v : Mem p π × Late.State (kinds p π)}
  {enc : Use × Digest → Bytes} {mat : Rho → Vec 6 Fq → List Fq} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat}
theorem rd_own (ν) (m : Mem p π) {sid i l} (hd : m.Dealt sid i) (hl : l ≤ p.T) : rd T z ν True m (.stream (T.keys (sid, i) l) sid i l) =
    ((m.streams (sid, i)).2 l).elim id (inlay (m.streams (sid, i)).1) (T (.inr (.inr (.inl (.stream (T.keys (sid, i) l) sid i l))))) := by
  unfold rd look
  simp only [hd, hl, and_true, if_true, drawn, side, priv, call, Prog.map_eq, Prog.bind_eq, Prog.bind, evalT]
  erw [if_pos rfl]; rfl
theorem parcelV_cut (ν ν' i i') {m m' : Mem p π} (hd : m.dealt = m'.dealt) (s) {x x' : Proc p π} (h₁ : x'.party = x.party) (h₂ : x'.duty = x.duty)
    (sid M o links k) {w w'} (hw : ∀ l, (M l).isSome → w l = w' l) :
    parcelV (cut T s) z ν i m x' sid M o links k w = parcelV T z ν' i' m' x sid M o links k w' := by
  funext l; unfold parcelV Proc.num
  rw [h₁, h₂, rd_cut T z ν ν' i i' m m' s (.kappa ..) hd trivial]
  simp only [rd_cut T z ν ν' i i' m m' s (.mask ..) hd trivial]
  cases h : M l with
  | none => rfl
  | some a => rw [hw l (by rw [h]; rfl)]
theorem parcelV_congr (ν ν') {m m' : Mem p π} (hd : m.dealt = m'.dealt) (x sid M o links k) {w w'} (hw : ∀ l, (M l).isSome → w l = w' l) :
    parcelV T z ν True m x sid M o links k w = parcelV T z ν' True m' x sid M o links k w' :=
  (parcelV_cut (s := lateStart) ν ν True True rfl rfl rfl _ _ _ _ _ fun _ _ => rfl).symm.trans (parcelV_cut ν ν' True True hd _ rfl rfl _ _ _ _ _ hw)
/-- The keys of a dealing, with the draw `k` for parties that are not listed and for coins. -/
def dealKeys (T : Table p π) (x : Proc p π) (sid : Digest) (M : Hellos p π) (k : (Party p → Key) × (Party p → Key)) :
    (Party p → Key) × (Party p → Key) := (fun l => if (M l).isSome then T.keys (sid, x.num x.party) (x.num l) else k.1 l, k.2)
/-- The header and the parcels of a dealing with the polynomials `c` and the items `w`. -/
def dealtHead (T : Table p π) (z : Seeds p.N π) (m : Mem p π) (x : Proc p π) (sid : Digest) (M : Hellos p π) (o : Party p → Sigs p π)
    (links : Party p → Option (π.kem.CT × Key)) (k : (Party p → Key) × (Party p → Key)) (c : Rows p (Poly p)) (w : Party p → Rows p Fq) :
    Head p × (Party p → Option (Parcel π)) :=
  let P := parcelV T z 0 True (m.deals x sid M 0) x sid M o links k w
  let d := (roll x.duty.who.com (listed M)).map fun l => T.hash (.parcel (P l))
  (⟨d, values x.duty.who.com (listed M) x.party (header (x.duty.rows M) c (gammaV T sid (x.num x.party) d)).sigma⟩, P)
theorem onT_seq (c : Tabs p π α) (f : α → Tabs p π β) : onT T (c >>= f) = onT T c >>= fun a => onT T (f a) := via_bind ..
/-- The end of a dealing in game 3, with the book `bk` and the list `L`. -/
def dealtOut (T : Table p π) (z : Seeds p.N π) (ω : Late.Draws (kinds p π)) (enc : Use × Digest → Bytes) (n : ℕ) (x : Proc p π) (M : Hellos p π)
    (o : Party p → Sigs p π) (m : Mem p π) (bk : Book p.N π) (sid : Digest) (links : Party p → Option (π.kem.CT × Key))
    (k : (Party p → Key) × (Party p → Key)) (w : Party p → Rows p Fq) (L : Log p π) : Shut (Sent p π × Mem p π × Log p π) :=
  let r := x.duty.rows M; let c := x.duty.who.com
  let h := dealtHead T z m x sid M o links k (dealt ω.1 c n) w
  let e := enc (.header, T.hash (.head sid (x.num x.party) (h.1.lines c)))
  π.sig.sign (z.id x.party).2 e >>= fun σ =>
    pure ({ head := some h, sigs := fun _ => σ }, { m.deals x sid M (fun l t => c.at (trim r (dealt ω.1 c n) t) l - w l t) with
      book := { bk with signed := (x.party, e) :: bk.signed }
      state := { m.state with procs := m.state.procs.set n { x with
        batch := some ⟨sid, M, {y | (o y.1 y.2).isSome}⟩, out := k.1, coins := k.2
        own := some h, mine := fun t => c.at (trim r (dealt ω.1 c n) t) x.party } } }, L)
/-- A dealing in game 3 after the encapsulations `y`, with the lists `l₁` and `L`. -/
def dealtRest (T : Table p π) (z : Seeds p.N π) (ω : Late.Draws (kinds p π)) (enc : Use × Digest → Bytes) (n : ℕ) (x : Proc p π) (M : Hellos p π)
    (o : Party p → Sigs p π) (m : Mem p π) (l₁ : Log p π) (y : (Party p → Option (π.kem.CT × Key)) × Book p.N π)
    (L : (Party p → Key) × (Party p → Key) → (Party p → Rows p Fq) → Log p π) : Shut (Sent p π × Mem p π × Log p π) :=
  if sizedV x M o y.1 then
    sample (unif ((Party p → Key) × (Party p → Key))) >>= fun k => sample (unif (Party p → Rows p Fq)) >>= fun w =>
      dealtOut T z ω enc n x M o m y.2 (T.hash (listNode x M o)) y.1 (dealKeys T x (T.hash (listNode x M o)) M k)
        (gaps (x.duty.rows M) x.duty.who.com (listed M) x.party w) (L k w)
  else pure ({}, { m with book := y.2 }, l₁)
theorem draw_choose {A A' B C : Type} (q : PMF A) (q' : PMF A') {P : C → Prop} {F : A → A' → Shut B} (G : A → A' → C → Shut B)
    (h : ∀ a a', ∃ L, P L ∧ F a a' = G a a' L) : ∃ L : A → A' → C, (∀ a a', P (L a a')) ∧
      (Prog.draw q fun a => Prog.draw q' (F a)) = sample q >>= fun a => sample q' >>= fun a' => G a a' (L a a') := by
  choose L h₁ h₂ using h; exact ⟨L, h₁, congrArg (Prog.draw q) (funext fun a => congrArg (Prog.draw q') (funext (h₂ a)))⟩
theorem bind_choose {A A' B C : Type} (c : Shut A) (f : A → A') {P : A → C → Prop} {F : A' → Shut B} (G : A → C → Shut B)
    (h : ∀ a, ∃ L, P a L ∧ F (f a) = G a L) : ∃ L : A → C, (∀ a, P a (L a)) ∧ (f <$> c) >>= F = c >>= fun a => G a (L a) := by
  choose L h₁ h₂ using h; exact ⟨L, h₁, by rw [bind_map_left]; exact congrArg _ (funext h₂)⟩
theorem cut_dealt (c : Committee p) (n t) : c.cut (dealt ω.1 c n t) = dealt ω.1 c n t := by
  funext k; unfold dealt Committee.cut; split <;> rfl
theorem trim_dealt (c : Committee p) (r n) (t) : c.cut (trim r (dealt ω.1 c n) t) = trim r (dealt ω.1 c n) t := by
  unfold trim; split
  · funext k; unfold Committee.cut; split <;> rfl
  · exact cut_dealt c n t
theorem dealAt_three (hr : p.rows ≤ 2 ^ 24) (n) {x : Proc p π} (hx : x.party ∉ p.C) (ok : x.duty.who.com.Ok)
    (few : ∀ l ∈ x.duty.who.com.members, x.num l ≤ p.T) (M a o) (m : Mem p π) (l) :
    if listV T z enc m.book x M a o then ∃ l₁, After T l l₁ (listA x M o) ∧
      ∃ L : _ → _ → _ → Log p π, (∀ y k w, l₁ <:+ L y k w) ∧ onT T (dealAt 3 z ω enc n x M a o m l) =
        serving z (linksC m.state.seeds x M o) m.book >>= fun y => dealtRest T z ω enc n x M o m l₁ y (L y)
    else ∃ l₁, l <:+ l₁ ∧ onT T (dealAt 3 z ω enc n x M a o m l) = pure ({}, m, l₁) := by
  obtain ⟨l₁, a₁, e₁⟩ := walk_checkList (T := T) (z := z) (ν := nth ω.2) (inlaid := True) (m := m) (b := m.book) enc m.state.seeds x M a o l
  unfold dealAt
  rw [eq_self (3 : Stage), onT_seq, onT_inside, e₁]
  split
  swap; · exact ⟨l₁, a₁.1, rfl⟩
  rename_i lv
  rw [if_pos lv] at a₁
  rw [Functor.map_map]
  refine ⟨l₁, a₁, bind_choose _ _ (P := fun _ (L : _ → _ → Log p π) => ∀ k w, l₁ <:+ L k w) (dealtRest T z ω enc n x M o m l₁) ?_⟩
  rintro ⟨links, bk⟩
  unfold dealtRest
  by_cases sz : sizedV x M o links
  swap; · exact ⟨fun _ _ => l₁, fun _ _ => List.suffix_refl _, by simp only [if_neg sz]; rfl⟩
  simp only [if_pos sz]
  refine draw_choose _ _ (fun k w => dealtOut T z ω enc n x M o m bk (T.hash (listNode x M o)) links (dealKeys T x (T.hash (listNode x M o)) M k)
    (gaps (x.duty.rows M) x.duty.who.com (listed M) x.party w)) fun k₀ w₀ => ?_
  have hL : ∀ i, (listed M i).isSome → i ∈ x.duty.who.com.members := fun i h => lv.2.2.1 i (by simpa [listed] using h)
  have hM : x.duty.who.com.f + 1 ≤ #{i | (listed M i).isSome} := by
    have := sz.1; have := ok.2.1; simp only [listed, Option.isSome_map]; omega
  unfold dealtOut
  generalize T.hash (listNode x M o) = sid
  generalize hw : gaps (x.duty.rows M) x.duty.who.com (listed M) x.party w₀ = w
  let r := x.duty.rows M; let c := x.duty.who.com; let k := dealKeys T x sid M k₀
  let m' : Mem p π := { m.deals x sid M (fun l t => c.at (trim r (dealt ω.1 c n) t) l - w l t) with book := bk }
  let s : Party p → Rows p Fq := fun l => if (M l).isSome then fun t => c.at (trim r (dealt ω.1 c n) t) l - w l t else 0
  have s₁ (l) : Gives T z (nth ω.2) True m' bk
      (if (M l).isSome then spread r <$> ask (.stream (k.1 l) sid (x.num x.party) (x.num l)) else pure 0) (s l) ∅ := by
    by_cases h : (M l).isSome
    swap; · simp only [s, if_neg h]; exact .pure _
    simp only [s, if_pos h]
    refine ((Gives.ask _).map _).mono ?_ (by simp)
    rw [show k.1 l = _ from if_pos h, rd_own _ m' ⟨_, List.mem_cons_self, rfl⟩ (few l (lv.2.2.1 l h))]
    simp only [m', Mem.deals, Function.update_self]
    erw [Alg.byList_num ok lv.2.2.1 _ h, Option.elim_some, Alg.spread_inlay (min_le_left ..) hr]
    funext t; subst hw
    by_cases q : r ≤ t.val ∧ t.val < p.rows
    · simp only [trim, gaps, r] at q ⊢; split_ifs <;> simp [Committee.at, trim, *]
    · exact if_neg q
  have q₁ : (fun t => through x.duty.who.com (listed M) x.party fun l => s l t) = trim r (dealt ω.1 c n) :=
    funext fun t => through_eq ok hL hM _ (trim_dealt c r n t) fun l hl => by
      have h : (M l).isSome := by simpa [listed] using seeded_listed hl
      simp [s, c, h, ← hw, gaps, show l ∈ seeded x.duty.who.com (listed M) x.party from hl]
  obtain ⟨l₂, a₂, e₂⟩ := (Gives.each s₁).walk l₁
  obtain ⟨l₃, a₃, e₃⟩ := (gives_parcels (T := T) (z := z) (ν := nth ω.2) (inlaid := True) (m := m') (b := bk) x sid M o links k
    fun l t => c.at (trim r (dealt ω.1 c n) t) l - s l t).walk l₂
  obtain ⟨l₄, a₄, e₄⟩ := (gives_gamma (T := T) (z := z) (ν := nth ω.2) (inlaid := True) (m := m') (b := bk) sid (x.num x.party)
    (dealtHead T z m x sid M o links k (dealt ω.1 c n) w).1.digests).walk l₃
  let e : Node p π := .head sid (x.num x.party) ((dealtHead T z m x sid M o links k (dealt ω.1 c n) w).1.lines c)
  refine ⟨(e, T.hash e) :: l₄, (a₂.1.trans (a₃.1.trans a₄.1)).trans (List.suffix_cons _ _), (onT_seq _ _).trans ?_⟩
  erw [pure_bind, onT_seq]
  simp only [hw]
  erw [onT_inside, e₂]
  simp only [congrFun q₁]
  erw [e₃, parcelV_congr _ 0 (m := m') (m' := m.deals x sid M 0) rfl x sid M o links k (w' := w) fun l h => by simp [s, h], e₄, walk_signOn enc hx]
  have hh (γ) : header r (fun t => trim r (dealt ω.1 c n) t) γ = header r (dealt ω.1 c n) γ := by
    unfold header; rw [show (fun t => trim r (dealt ω.1 c n) t) = trim r (dealt ω.1 c n) from rfl, trim_trim]
  simp only [_root_.map_bind, LawfulMonad.bind_assoc, walk_pure, map_pure, pure_bind]
  erw [hh]; rfl
variable [Inhabited π.kem.EK]
/-- A list that a process hashes before it deals names no batch with a dealer at its number. -/
theorem Sound.unused {ν inl} {m : Mem p π} {l l' : Log p π} (S : Sound T z ν inl enc m l) (hν : Nonces p ν) (hc : ¬ Clash l') (sub : l ⊆ l') {n : ℕ} {x}
    (hx : m.state.procs[n]? = some x) {M a o} (ok : listV T z enc m.book x M a o) {sid} (hl : (listNode x M o, sid) ∈ l')
    {w} (hw : DealerAt m.state (sid, x.num x.party) w) : False := by
  obtain ⟨k, hk, F⟩ := S.fine hw.1.1
  obtain ⟨b, h₁, rfl⟩ := hw.1.batch
  obtain ⟨e₁, e₂, -⟩ := Node.list.inj (same hc (sub (F.listed b h₁).1) hl)
  have F' := S.procs n x hx
  have j := S.job_eq (fun q => hc (q.mono sub)) hw.1.1 (List.mem_of_getElem? hx) e₁
  have ep : w.party = x.party := F'.num_inj (j.who ▸ F.member) F'.member ((congrFun j.num _).symm.trans hw.2)
  rw [j.who] at e₂
  have this := (F.listed b h₁).2.1
  rw [Reading.hellos_inj F'.ok (j.who ▸ F.within b h₁) ok.2.2.1 e₂, ep, ok.2.1] at this
  cases hν n k F'.honest.2.1 F.honest.2.1 (by rw [← F'.honest.2.2, ← F.honest.2.2]; exact (Prod.mk.inj (Option.some.inj this)).1)
  cases hx.symm.trans hk
  rw [ok.1] at h₁; cases h₁
theorem late_deal {s : Late.State (kinds p π)} {n : ℕ} {y M obj} (d) (hy : s.procs[n]? = some y)
    (cond : y.batch = none ∧ M y.party = some y.hello ∧ (∀ i, (M i).isSome → i ∈ y.job.com.members) ∧ y.job.com.T ≤ Late.count M ∧
      Late.count M ≤ y.job.com.T + y.job.com.f ∧ (∀ i ∉ p.C, ∀ m ∈ M i, ∃ y' ∈ s.procs, y'.party = i ∧ y'.job = y.job ∧ y'.hello = m) ∧
      (∀ b ∈ obj, (M b.1).isSome ∧ (M b.2).isSome ∧ (b.1 ∈ p.C ∨ b.2 ∈ p.C)) ∧ (kinds p π).sized (Late.count M) d)
    {sid} (sd : dig T z mat (.list y.job M obj y.named) = sid) :
    ∃ l r, ∀ (f : _ → Outer p π β), sim T z ω mat Γ H E (ideal (.deal n M obj d) >>= f) s =
      let c := y.job.com
      let k : Late.Head (kinds p π) := ⟨d, ((kinds p π).coeff c (listed M) y.party).symm
        (header (Late.rows y.job M) (dealt ω.1 c n) (gammaV T sid (Late.num c y.party) d)).sigma⟩
      let y' : Late.Proc (kinds p π) := { y with batch := some (sid, M), own := some k }
      sim T z ω mat Γ H E (f ((p.C ∩ c.members).toList.flatMap fun i => List.ofFn fun t => c.at (trim (Late.rows y.job M) (dealt ω.1 c n) t) i,
        some (y'.toFace, r))) { s with procs := s.procs.set n y', log := l } := by
  subst sd
  refine ⟨?_, ?_, fun f => ?_⟩
  rotate_left 2
  rw [sim_bind, sim_ideal]
  simp only [Late.drive, Late.Move.proc, hy]
  erw [if_pos cond, act_bind, act_hash, pure_bind]
  simp only [face, Late.Move.proc, set_self hy, Option.map_some]
  rfl
theorem sim_keysAt (x : Proc p π) (sid M s) (f : _ → Outer p π β) : sim T z ω mat Γ H E (lift (keysAt x sid M) >>= f) s =
    sample (unif ((Party p → Key) × (Party p → Key))) >>= fun k => sim T z ω mat Γ H E (f (dealKeys T x sid M k)) s := by
  rw [sim_bind, sim_lift]; rfl
/-- The late game names the batch as the typed party does. -/
theorem dig_list {l : Log p π} (hl : ∀ a ∈ l, a.2 = T.hash a.1) {d : Duty p π} (h : Tasked z l d) (M o) :
    dig T z mat (.list (job' d) M o (keyOf d)) = T.hash (.list d.task (hellos d.who.com M) (pairs d.who.com o)) := by
  have w := (h.who.digests hl).2
  unfold job' keyOf
  cases hj : d.job with
  | keygen => rw [show d.task = _ from hl _ (h.keygen hj).1, w]; rfl
  | sign => rw [show d.task = _ from hl _ (h.sign hj).1, show d.key.2.2 = _ from hl _ (h.sign hj).2, w]; rfl
  | reshare =>
    obtain ⟨⟨_, _, h₁, N⟩, h₂, -⟩ := h.reshare hj
    rw [show d.task = _ from hl _ h₁, show d.key.2.2 = _ from hl _ h₂, w, (N.digests hl).2]; rfl
theorem step_deal : Step.Deal := by
  intro p π _ T z ω enc mat Γ G H E ⟨_, hr, _, he⟩ _ hω n M a o u v hc ht S R
  refine mirrors_of T z ω enc mat Γ H E _ hc ht ?_
  have len := R.shadows.length_eq
  rcases hx : u.1.state.procs[n]? with _ | x
  · have e (s : State p π) (h : s.procs[n]? = none) : drive enc mat Γ H E z.public (.deal n M a o) s = pure ({}, s) := by
      simp only [drive, Move.proc, h]
    have h' : v.1.state.procs[n]? = none := by rwa [List.getElem?_eq_none_iff, ← len, ← List.getElem?_eq_none_iff]
    have e₁ : moveAt 3 z ω enc mat Γ H E (.deal n M a o) u.1 u.2 = pure ({}, u.1, u.2) := by
      simp only [moveAt, Move.proc, hx, noted]
      rw [if_neg (by decide), sieve_other Γ H E _ trivial, pure_bind, e _ hx]; rfl
    have e₂ : mimic z enc mat Γ H E (.deal n M a o) v.1 = pure ({}, v.1) := by
      simp only [mimic, Move.proc, h', sieve_other Γ H E v.1 (mv := .deal n M a o) trivial, pure_bind, e _ h']; rfl
    rw [e₁, e₂]; exact Cp.pure fun _ => ⟨rfl, R⟩
  obtain ⟨s₀, m₀, p₀, hx'⟩ := R.shadow hx
  have F := S.procs n x hx
  have hxm := List.mem_of_getElem? hx
  have e₁ := dealAt_three (T := T) (z := z) (ω := ω) (enc := enc) hr n F.honest.1 F.ok (fun _ => F.num_le) M a o u.1 u.2
  have e₀ : moveAt 3 z ω enc mat Γ H E (.deal n M a o) u.1 u.2 = dealAt 3 z ω enc n x M a o u.1 u.2 := by
    unfold moveAt; simp only [Move.proc, hx]
  obtain ⟨l₂, -, e₂⟩ := walk_checkList (T := cut T v.2) (z := z) (ν := 0) (inlaid := True) (m := v.1) (b := u.1.book) enc u.1.state.seeds x M a o []
  rw [e₀]
  unfold mimic; simp only [Move.proc, hx']
  rw [sim_bind, sim_run T z ω mat Γ H E _ _ _ _ [], show v.1.state.seeds = u.1.state.seeds by rw [R.state], R.book]
  erw [e₂]
  rw [show listV (cut T v.2) z enc u.1.book x M a o = listV T z enc u.1.book x M a o from rfl]
  split at e₁
  swap
  · rename_i no
    obtain ⟨l₁, s₁, e₁⟩ := e₁
    rw [e₁, if_neg no]; exact Cp.pure fun _ => ⟨rfl, R.flags s₁.subset⟩
  rename_i ok
  obtain ⟨l₁, a₁, L, sub, e₁⟩ := e₁
  rw [e₁, if_pos ok, Functor.map_map, bind_map_left]
  refine Cp.same _ fun ⟨links, bk⟩ => ?_
  unfold dealtRest
  by_cases sz : sizedV x M o links
  swap
  · simp only [if_neg sz]; exact Cp.pure fun _ => ⟨rfl, R.flags a₁.1.subset⟩
  simp only [if_pos sz]
  by_cases cl : Clash l₁
  · exact Cp.of_leaves _ (Q := fun y => Clash y.2.2) (leaves_bind_all _ fun k => leaves_bind_all _ fun w => leaves_bind_all _ fun _ =>
      cl.mono (sub _ k w).subset) fun _ _ a b => (b a).elim
  obtain ⟨y, hy, tw⟩ := R.procs n x hx
  have hL : ∀ i, (listed M i).isSome → i ∈ x.duty.who.com.members := fun i h => ok.2.2.1 i (by simpa [listed] using h)
  have hM : x.duty.who.com.f + 1 ≤ #{i | (listed M i).isSome} := by
    have := sz.1; have := F.ok.2.1; simp only [listed, Option.isSome_map]; omega
  have hν := apart_of hω
  have cond (d : List Digest) (hd : d.length = (roll x.duty.who.com (listed M)).length) :
      y.batch = none ∧ M y.party = some y.hello ∧ (∀ i, (M i).isSome → i ∈ y.job.com.members) ∧ y.job.com.T ≤ Late.count (κ := kinds p π) M ∧
      Late.count (κ := kinds p π) M ≤ y.job.com.T + y.job.com.f ∧
      (∀ i ∉ p.C, ∀ m ∈ M i, ∃ y' ∈ v.2.procs, y'.party = i ∧ y'.job = y.job ∧ y'.hello = m) ∧
      (∀ b ∈ ({y | (o y.1 y.2).isSome} : Finset (Party p × Party p)), (M b.1).isSome ∧ (M b.2).isSome ∧ (b.1 ∈ p.C ∨ b.2 ∈ p.C)) ∧
      (kinds p π).sized (Late.count (κ := kinds p π) M) d := by
    rw [tw.com]
    refine ⟨by rw [tw.batch, ok.1]; rfl, by rw [tw.party, tw.hello]; exact ok.2.1, ok.2.2.1, sz.1, sz.2.1, fun i hi b hb => ?_, fun b hb => ?_, ?_⟩
    · have := ok.2.2.2.1 i
      rw [Option.mem_def.1 hb] at this
      obtain ⟨w, hw, e₂, e₃, e₄⟩ := S.hello he a₁ cl hi (.inr (.inl ⟨i, b, hb, rfl⟩)) this
      obtain ⟨k, hk⟩ := List.getElem?_of_mem hw
      obtain ⟨y', hy', tw'⟩ := R.procs k w hk
      exact ⟨y', List.mem_of_getElem? hy', tw'.party.trans e₂, by rw [tw'.job, tw.job, (S.job_eq hc hw hxm e₃).late], tw'.hello.trans e₄⟩
    · obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 (mem_filter.1 hb).2
      have := ok.2.2.2.2 b.1 b.2
      rw [hs] at this
      refine ⟨this.2.2.1, this.2.2.2, or_iff_not_imp_left.2 fun h => ?_⟩
      exact S.objection he a₁ cl hxm h (ok.2.2.1 _ this.2.2.2) (.inr (.inr ⟨b.1, b.2, by rw [hs]; rfl, rfl⟩)) this.1
    · exact hd.trans ((ranked_length _ _).trans (by simp only [listed, Option.isSome_map]; rfl))
  have sd : dig T z mat (.list y.job M {y | (o y.1 y.2).isSome} y.named) = T.hash (listNode x M o) := by
    rw [tw.job, tw.named]; exact dig_list S.log F.task M _
  have hl : (listNode x M o, T.hash (listNode x M o)) ∈ l₁ := a₁.2.1 _ (.inl rfl)
  have free {w} (hw : DealerAt u.1.state (T.hash (listNode x M o), x.num x.party) w) : False := S.unused hν cl a₁.1.subset hx ok hl hw
  unfold dealtOut
  simp only [cut_hash]
  generalize T.hash (listNode x M o) = sid at free sd hl
  rw [sim_keysAt]
  refine Cp.same _ fun k₀ => ?_
  rw [sim_sample, show dealKeys T { x with s1 := s₀, mine := m₀, points := p₀ } sid M k₀ = dealKeys T x sid M k₀ from rfl]
  refine Cp.same _ fun w₀ => ?_
  generalize dealKeys T x sid M k₀ = k
  generalize hw : gaps (x.duty.rows M) x.duty.who.com (listed M) x.party w₀ = w
  rw [sim_gives T z ω mat Γ H E (gives_parcels { x with s1 := s₀, mine := m₀, points := p₀ } sid M o links k w)]
  erw [parcelV_cut (x := x) (m' := u.1.deals x sid M 0) (w' := w) 0 0 True True (congrArg (_ :: ·) R.dealt) v.2 rfl rfl sid M o links k fun _ _ => rfl]
  obtain ⟨ll, fr, e₃⟩ := late_deal (β := Sent p π × Mem p π) (ω := ω) (Γ := Γ) (H := H) (E := E)
    (dealtHead T z u.1 x sid M o links k (dealt ω.1 x.duty.who.com n) w).1.digests hy (cond _ (List.length_map _)) sd
  erw [e₃]
  simp only [Option.bind_some, Option.elim_some, tw.rows, tw.num, tw.com, tw.party]
  rw [sim_signOn F.honest.1]
  have cσ (γ) := Alg.cut_header (x.duty.rows M) (q := dealt ω.1 x.duty.who.com n) (cut_dealt _ n) γ
  erw [Alg.coeff_symm (π := π) F.ok hL hM (cσ _), Alg.coefficients_values F.ok hL hM (cσ _)]
  refine Cp.same _ fun σ => Cp.pure fun _ => ⟨rfl, ?_⟩
  have grow : u.2 ⊆ L (links, bk) k₀ w₀ := (a₁.1.trans (sub _ k₀ w₀)).subset
  have other {j : ℕ} {x₂} (h : u.1.state.procs[j]? = some x₂) {b} (hb : b ∈ x₂.batch) : (b.sid, x₂.num x₂.party) ≠ (sid, x.num x.party) := fun e =>
    free (w := x₂) (by rw [← e]; exact ⟨.own (List.mem_of_getElem? h) hb, rfl⟩)
  have id₀ := F.idle ok.1
  have later (x₁ : Proc p π) (e₁ : x₁.party = x.party) (e₂ : x₁.duty = x.duty) (e₃ : x₁.seen = x.seen) :
      Later u.1.state.procs (u.1.state.procs.set n x₁) := .set hx e₁ e₂ (by rw [ok.1]; nofun) (by unfold Told; rw [e₃]; exact id)
  have apart {j : ℕ} {x₂} (h : u.1.state.procs[j]? = some x₂) {b} (hb : b ∈ x₂.batch) {V} (hV : V ∈ x₂.seen) {i} (hi : i ∈ V.D) (hC : i ∈ p.C) :
      (b.sid, x₂.num i) ≠ (sid, x.num x.party) := fun e => by
    have F₂ := S.procs j x₂ h
    obtain ⟨rfl, e'⟩ := Prod.mk.inj e
    have q := S.job_eq hc (List.mem_of_getElem? h) hxm (Node.list.inj (same cl (a₁.1.subset (F₂.listed b hb).1) hl)).1
    exact F.honest.1 (F.num_inj (q.who ▸ F₂.within b hb i (F₂.dealers_listed hb hV hi)) F.member ((congrFun q.num i).symm.trans e') ▸ hC)
  have old {m' : Mem p π} {c} (e : m'.dealt = ((sid, x.num x.party), c) :: u.1.dealt) {a i} (ne : (a, i) ≠ (sid, x.num x.party)) :
      u.1.Dealt a i ↔ m'.Dealt a i := by
    unfold Mem.Dealt; rw [e]
    exact ⟨fun ⟨g, hg, q⟩ => ⟨g, List.mem_cons_of_mem _ hg, q⟩, fun ⟨g, hg, q⟩ =>
      ⟨g, (List.mem_cons.1 hg).resolve_left (by rintro rfl; exact ne q.symm), q⟩⟩
  clear e₁ e₀ e₂ e₃ cond
  refine { R with
    state := ?_, shadows := both_set R.shadows n rfl, book := rfl, dealt := congrArg (_ :: ·) R.dealt, shown := ?_, streams := ?_
    length := by simp [R.length], procs := ?_, first := R.first_later (later _ rfl rfl rfl)
    gifts := fun g hg => (R.gifts g hg).later (later _ rfl rfl rfl) rfl, pads := ?_, backed := ?_, filled := ?_ }
  · dsimp only; rw [R.state]
  · intro b l ⟨g, hg, e, h⟩
    simp only [Mem.deals]
    by_cases q : b = (sid, x.num x.party)
    · subst q
      have no : g ∉ u.1.dealt := fun h => let ⟨_, h, _⟩ := S.dealt g h; free (e ▸ h)
      obtain rfl := (List.mem_cons.1 hg).resolve_right no
      obtain ⟨i, hi, rfl⟩ := mem_image.1 (h.resolve_right fun h => let ⟨_, h⟩ := S.opened _ h; free h)
      erw [Function.update_self, Function.update_self]
      refine ⟨rfl, Alg.byList_congr fun j hj e => ?_⟩
      obtain rfl := Alg.num_inj F.ok (ok.2.2.1 j hj) (mem_inter.1 hi).2 e
      funext t
      have h := List.idxOf_lt_length_of_mem (mem_toList.2 hi)
      have := Alg.getD_flatMap (p.C ∩ x.duty.who.com.members).toList
        (fun i t => x.duty.who.com.at (trim (x.duty.rows M) (dealt ω.1 x.duty.who.com n) t) i) [] h t
      rw [List.append_nil, List.getElem_idxOf] at this
      rw [Pi.sub_apply, if_pos hi, Pi.sub_apply, this]
    · erw [Function.update_of_ne q, Function.update_of_ne q]
      exact R.shown b l ⟨g, (List.mem_cons.1 hg).resolve_left (by rintro rfl; exact q e.symm), e, h⟩
  · intro j x₂ h b hb
    simp only [Mem.deals]
    rcases set_cases h with ⟨rfl, rfl⟩ | ⟨-, h⟩
    · cases hb; erw [Function.update_self, Function.update_self]
    · erw [Function.update_of_ne (other h hb), Function.update_of_ne (other h hb)]; exact R.streams j x₂ h b hb
  · intro j x₂ h
    rcases set_cases h with ⟨rfl, rfl⟩ | ⟨ne, h⟩
    · have sy : y.said = [] := by have := tw.said; rw [id₀.2.2.1] at this; exact List.forall₂_nil_left_iff.1 this
      refine ⟨_, set_self hy, rfl, tw.job, tw.hello, ?_, tw.named, ?_, rfl, rfl, tw.seen, tw.halted, tw.points, ?_, tw.views, ?_⟩
      · have := tw.share; rw [Late.State.share, tw.party] at this; exact this
      · have := tw.line; rw [tw.party] at this; exact this
      · dsimp only; rw [id₀.2.2.1, sy]; exact .nil
      · dsimp only; rw [sy]; nofun
    · obtain ⟨y₂, a, b⟩ := R.procs j x₂ h
      exact ⟨y₂, by rwa [List.getElem?_set_ne ne.symm], b.disk rfl rfl grow⟩
  · intro j x₂ y₂ h h' b hb V hs
    rcases set_cases h with ⟨rfl, rfl⟩ | ⟨ne, h⟩
    · rw [show _ = x.seen from rfl, id₀.2.1] at hs; cases hs
    · rw [List.getElem?_set_ne ne.symm] at h'
      exact fun i hi hC => (R.pads j x₂ y₂ h h' b hb V hs i hi hC).trans
        (padKey_dealt _ _ _ _ _ (old rfl (other h hb)) (old rfl (apart h hb hs hi hC)))
  · intro x₂ h
    rcases List.mem_or_eq_of_mem_set h with h | rfl
    · exact R.backed x₂ h
    · exact R.backed x hxm
  · intro j x₂ x₃ h h' b hb g hg
    simp only [Mem.deals]
    rcases set_cases h with ⟨rfl, rfl⟩ | ⟨ne, h⟩
    · rw [set_self hx'] at h'
      cases h'; cases hb; cases hg
      erw [Function.update_self, Function.update_self]
      simp only [dealtHead, Alg.coefficients_values F.ok hL hM (cσ _), ← hw, gaps_gaps, true_and]
      refine ⟨if_neg fun q => F.honest.1 (mem_inter.1 q).1, fun _ l hl h => (Alg.byList_num F.ok ok.2.2.1 _ h).trans ?_⟩
      rw [Pi.sub_apply, if_neg fun q => hl (mem_inter.1 q).1]; rfl
    · rw [List.getElem?_set_ne ne.symm] at h'
      erw [Function.update_of_ne (other h hb), Function.update_of_ne (other h hb)]; exact R.filled j x₂ x₃ h h' b hb g hg
end Gyre.Records.Typed.Lifted
