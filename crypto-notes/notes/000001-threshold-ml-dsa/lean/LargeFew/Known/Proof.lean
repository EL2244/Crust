import LargeFew.Known.Statement
import LargeFew.Proof.Wire.Fresh.Terms
import LargeFew.Proof.Wire.Sampled

/-! # Known values change no chance: the proof -/
noncomputable section
namespace LargeFew.Wire.Known
open Common Common.KeyOnly SeedEngine Finset Function Classical Fresh
open MoulinTables (Name Shares)
open MoulinCores (Costs costs_iff)
open OutsideTables.Wire (Grid)
open Ends (Hashed)
open Sampling (leaves_all leaves_map leaves_serve)
variable {p : Profile} {R : Rings p} {X α σ : Type} {Y : X → Type} {t : Values R} {C C' : Finset p.Helper} {Cs : Finset p.Signer} {Q : ℕ} {key : Key} {x : p.Req}

/-! ## The shift reaches the known sums -/
theorem weigh_through {F V S : Type} [CommRing F] [AddCommGroup V] [Module F V] {G : Grid p.Helper S F} (h : G.Apart) {U : Finset S} {O : Finset p.Helper}
    (sub : C ⊆ C') (m : S → V) {s : S} (hs : s ∈ U) (d : #C' + #U - 1 < #O) : ∑ a ∈ O \ C, G.pts.weight (G.slots.x s) O a • through G U C' m 0 a = m s := by
  refine Eq.trans (sum_subset (by simp) fun a ha hn => ?_) ((fits_through (m := m) (y := 0) h hs).weigh d)
  replace ha : a ∈ O := by simpa using ha
  exact (congrArg _ (through_mem h (sub (by simpa [ha] using hn)))).trans (smul_zero _)
theorem weigh_shift (ok : Fine R C Cs C') (sz : Sized x) (j) {s : Slot R} (hs : s.val < x.slots) :
    weigh x C (shift t C C' x · j) s = weigh x Cᶜ (t.streams x · j) s := by
  obtain ⟨k₁, k₂⟩ := ok.rings.slots _ _ sz.2
  obtain ⟨a₁, a₂, a₃⟩ := ok.rings.apart
  funext z
  by_cases hz : z.Used x
  swap; · simp only [weigh, if_neg hz]
  have n := (ok.rings.senders x sz z).1
  have hU : s ∈ ({s | s.val < x.slots} : Finset (Slot R)) := by simpa using hs
  rw [weigh, if_pos hz]
  cases z with
  | u | keyU | gram | keyGram | rho | key | screen | keyRho | factor | factorScreen =>
    exact weigh_through a₁ ok.sub _ hU (lt_of_lt_of_le (by rw [ok.card, card_slots k₂]; simp only [Line.need]; omega) n)
  | screen₂ | keyBit | factor₂ | factorScreen₂ =>
    exact weigh_through a₂ ok.sub _ hU (lt_of_lt_of_le (by rw [ok.card, card_slots k₂]; simp only [Line.need]; omega) n)
  | s₁ i =>
    refine (weigh_through a₃ ok.sub _ (mem_univ ()) (lt_of_lt_of_le (by simp [ok.card, Line.need]) n)).trans ?_
    exact sum_eq_single_of_mem (⟨0, by omega⟩ : Slot R) (by simp) fun b hb ne => (ne (Fin.ext (by simpa using hb))).elim
  | noise g s' =>
    have big : #C < #((Line.noise g s' : Row R).senders x) := by
      have := card_le_card ok.sub; have := ok.card; have := ok.rings.panels _ _ sz.2
      rw [Line.senders, card_image_of_injective _ (ok.ok.distinct _ _), show #_ = p.T₁ from (ok.ok.base.panels 0).1 default]
      omega
    obtain ⟨a, ha⟩ := min_of_nonempty (sdiff_nonempty_of_card_lt_card big)
    refine (sum_eq_single_of_mem a (mem_of_min ha) fun b _ ne => if_neg fun e => ne ?_).trans (if_pos ha)
    exact (WithTop.coe_injective (ha.symm.trans e)).symm
theorem weigh_all (T r : p.Helper → Rows R) : weigh x ∅ (fun a => if a ∈ C then T a else r a) = weigh x C r + weigh x Cᶜ T := by
  funext s z
  simp only [weigh, Pi.add_apply]
  split_ifs
  · rw [sdiff_empty, ← sum_filter_add_sum_filter_not _ (· ∈ C), add_comm]
    exact congrArg₂ (· + ·) (sum_congr (by ext; simp) fun a ha => by rw [if_neg (mem_sdiff.1 ha).2])
      (sum_congr (by ext; simp) fun a ha => by rw [if_pos (by simpa using (mem_sdiff.1 ha).2)])
  · exact (add_zero _).symm
theorem shares_eq (ok : Fine R C Cs C') (sz : Sized x) (j) (r : p.Helper → p.Signer → Rows R) (s : Slot R) (hs : s.val < x.slots) :
    weigh x ∅ (fun a => if a ∈ C then t.streams x a j else (r - shift t C C' x) a j) s = weigh x C (r · j) s := by
  rw [weigh_all, Pi.add_apply, ← weigh_shift ok sz j hs, ← Pi.add_apply, weigh_eq, weigh_eq, ← map_add, weigh_eq]
  exact congrFun (congrArg _ (funext fun a => sub_add_cancel (r a j) _)) s
theorem atPlace_congr {l : Listing p} (v : l.Valid) (k : 1 ≤ l.coin.1.slots) {σ σ' : Slot R → Rows R} (e : ∀ s : Slot R, s.val < l.coin.1.slots → σ s = σ' s)
    {A : Type} [Zero A] (i) (f : Rows R → Fin p.most → Fin p.most → Slot R → A) : atPlace σ l i f = atPlace σ' l i f := by
  unfold atPlace
  dsimp only
  split_ifs with h
  swap; · rfl
  rw [e]
  by_cases hi : i < l.positions.length
  · obtain ⟨z, -, s, hs, a, -⟩ := v.pairs (l.at i) (by rw [Listing.at_eq hi]; exact List.getElem_mem hi)
    simpa only [a, Nat.unpair_pair] using hs
  · simp only [Listing.at, List.getD_eq_default _ _ (not_lt.1 hi), Nat.unpair_zero]
    exact k

/-! ## Tables read through a bijection -/
theorem aside_turn {Z Z' : Type} {V : Z → Type} {V' : Z' → Type} (ν : (z : Z') → PMF (V' z)) (e : (z : Z') → V' z → V' z) (he : ∀ z, (ν z).map (e z) = ν z)
    {ρ : (y : Z ⊕ Z') → Prog (Z ⊕ Z') (Two V V') (Two V V' y)} (hl : ∀ y, ρ (.inl y) = call (Sum.inl y)) (hr : ∀ z, ρ (.inr z) = e z <$> call (R := Two V V') (Sum.inr z))
    (P : Prog (Z ⊕ Z') (Two V V') α) (T) :
    (Prod.fst <$> (P.via ρ).serve (keeps ν) T).Same (Prod.fst <$> P.serve (keeps ν) fun z => (T z).map (e z)) := by
  induction P using Prog.induction_do generalizing T with
  | hp a => rfl
  | hs γ l k ih =>
    simp only [via_bind, via_sample, serve_seq, serve_sample, bind_map_left, _root_.map_bind]
    exact .right _ fun b => ih b T
  | hc y k ih =>
    simp only [via_bind, via_call, serve_seq, serve_call, _root_.map_bind]
    rcases y with y | z
    · simp only [hl, serve_call, keeps, bind_map_left]
      exact .right _ fun b => ih b T
    · rcases h : T z with _ | v <;> simp only [hr, serve_map, serve_call, keeps, h, Option.map_none, Option.map_some, bind_map_left, pure_bind, map_pure]
      · refine .trans (.right _ fun v => (ih _ _).trans (.of_eq ?_)) ((Prog.Same.sample_map (ν z) (e z) _).symm.trans (by rw [he]))
        congr 2; funext y
        by_cases q : y = z
        · subst q; simp only [update_self, Option.map_some]
        · simp only [update_of_ne q]
      · exact ih _ _
variable (t C C') in
def turn : (z : Table R) → z.Val → z.Val | .streams x => (· - shift t C C' x) | _ => id
variable (t C C') in
def turned : (y : X ⊕ Table R) → With R X Y (Two Y Table.Val y) | .inl z => call (R := Two Y Table.Val) (.inl z) | .inr z => turn t C C' z <$> look z
theorem turn_law (z : Table R) : (Table.law z).map (turn t C C' z) = Table.law z := by
  cases z with
  | streams x => exact unif_map_equiv (Equiv.subRight _)
  | _ => exact PMF.map_id _
theorem via_mapM {β : Type} (f : α → With R X Y β) (l : List α) : (l.mapM f).via (turned t C C') = l.mapM fun a => (f a).via (turned t C C') := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.mapM_cons, via_bind, via_pure, ih]
theorem via_elim {β : Type} (o : Option α) (a : With R X Y β) (f : α → With R X Y β) :
    (o.elim a f).via (turned t C C') = o.elim (a.via (turned t C C')) fun v => (f v).via (turned t C C') := by cases o <;> rfl
theorem booked_via (gate y W) (seed : Hashed R Word) :
    Prog.via (α := no_index (y.Reply × Desk R)) (turned t C C') (booked C Cs Q key gate y W seed) = booked C Cs Q key gate y W (seed.via (turned t C C')) := by
  unfold booked
  rw [via_map, via_serve]
  congr 2; funext z V
  rcases z with z | z
  · simp only [via_map, via_call, turned]
  · cases z <;> simp only [via_map, via_sample]
theorem hand_via (V ν a) : (hand C C' Cs key V ν x a : With R X Y _).via (turned t C C') =
    (fun u => (u.1 + sentBy x a (∑ j ∈ x.signers \ Cs, shift t C C' x a j), u.2)) <$> hand C C' Cs key V ν x a := by
  simp only [hand, eachAttempt, via_bind, via_each, via_ite, look, via_call, turned, turn, id_map, via_pure, via_map, _root_.map_bind, map_pure, bind_map_left]
  refine congrArg _ (funext fun G => congrArg _ (funext fun r => congrArg _ (funext fun d => congrArg pure (Prod.ext (funext fun z => ?_) rfl))))
  simp only [sentBy, Pi.add_apply, Pi.sub_apply, Finset.sum_apply, sum_sub_distrib]
  split_ifs
  exacts [by abel, (add_zero _).symm]
theorem macs_via (a) : (macs Cs x a : With R X Y _).via (turned t C C') = macs Cs x a := by
  simp only [macs, via_each, via_ite, look, via_call, turned, turn, id_map, via_pure]
section Views
variable (ok : Fine R C Cs C') {B : Book p} (h : B.Local Cs) {j n v} (e : B.lists j n = some v)
include ok h e
theorem send_via : (send t C Cs j v : With R X Y _).via (turned t C C') = Wire.send C Cs j v := by
  have l := (h.opened j n v e).listed
  have a (r) {A : Type} [Zero A] := atPlace_congr (A := A) (h.valid l) (ok.rings.slots _ _ (h.past l).sized.2).1 (shares_eq (t := t) ok (h.past l).sized j r)
  simp only [send, Wire.send, shares, Wire.shares, keys, bodies, chain, via_bind, via_each, via_ite, via_mapM, look, via_call, turned, turn, id_map, via_pure, via_map,
    bind_map_left, Functor.map_map]
  refine congrArg _ (funext fun r => ?_)
  rw [show terms _ v = terms (weigh v.list.coin.1 C (r · j)) v from by simp only [terms_raw, raw]; congr 2 <;> simp only [← a r] <;> rfl]
theorem respond_via (i) : (respond t C j (home v i) i : With R X Y _).via (turned t C C') = Wire.respond C j (home v i) i := by
  have l := (h.opened j n v e).listed
  simp only [respond, Wire.respond, shares, Wire.shares, via_bind, look, via_call, turned, turn, id_map, via_map, bind_map_left, Functor.map_map]
  refine congrArg _ (funext fun r => ?_)
  exact congrArg (fun z : Vec 5 Fq => (look (.sigma (home v i) i j true) : With R X Y _) >>= fun k => (z + ·) <$> look (.hash (.lock (home v i) i j k)))
    (atPlace_congr (h.valid l) (ok.rings.slots _ _ (h.past l).sized.2).1 (shares_eq (t := t) ok (h.past l).sized j r) i (t₅ (home v i) i))
end Views

/-! ## Moves -/
theorem bind_congr {β : Type} {P : α → Prop} {c : Prog X Y α} (h : Leaves P c) {f g : α → Prog X Y β} (e : ∀ a, P a → f a = g a) : c >>= f = c >>= g := by
  induction c with
  | ret a => exact e a h
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b (h b))
  | ask z k ih => exact congrArg (Prog.ask z) (funext fun b => ih b (h b))
variable (Cs) in
/-- What the moves keep of the book. -/
def Held (k : Option Public) (B : Book p) : Prop := B.Local Cs ∧ B.key = k
theorem booked_none {W : Desk R} (h : W.book.key = none) (gate) {y : Call p} (hy : y ≠ .key) (seed : Hashed R Word) :
    booked C Cs Q key gate y W seed = pure (y.refuse, W) := by
  unfold booked Book.step
  rw [h]
  cases y <;> first | rfl | exact (hy rfl).elim
theorem booked_next (W : Desk R) (gate y) (seed : Hashed R Word) :
    Leaves (fun r => Book.Next C Cs Q (fun z => z = y ∧ gate) W.book r.2.book) (booked C Cs Q key gate y W seed) :=
  leaves_map (leaves_serve (Book.step_next (C := C) (Cs := Cs) (Q := Q) gate y W.book) _ _)
theorem booked_local {W : Desk R} (h : W.book.Local Cs) (gate y) (seed : Hashed R Word) : Leaves (·.2.book.Local Cs) (booked C Cs Q key gate y W seed) :=
  Ends.leaves_mono (booked_next W gate y seed) fun _ q => h.next q
theorem booked_held {k} {W : Desk R} (h : Held Cs k W.book) (gate) {y : Call p} (hy : y ≠ .key) (seed : Hashed R Word) :
    Leaves (Held Cs k ·.2.book) (booked C Cs Q key gate y W seed) := by
  by_cases e : W.book.key = none
  · rw [booked_none e gate hy]; exact h
  · exact Ends.leaves_mono (booked_next W gate y seed) fun _ q => ⟨h.1.next q, (Ends.next_key q e).trans h.2⟩
theorem booked_key {k} {W : Desk R} (h : Held Cs k W.book) (u : ∀ y ∈ k, y = key.pub) : ∃ r W', (booked C Cs Q key True .key W).Same (pure (r, W')) ∧
    Held Cs (k.or r) W'.book ∧ ∀ y ∈ k.or r, y = key.pub := by
  obtain ⟨h, e⟩ := h
  unfold booked Book.step
  rw [e]
  rcases k with _ | k
  · by_cases c : W.book.keyed
    · exact ⟨none, W, .of_eq (by simp only [if_pos c]; rfl), ⟨h, e⟩, nofun⟩
    · refine ⟨if MoulinTables.KeyTest key.2 then some key.pub else none, _, by simp only [if_neg c]; exact .sample_pure _ _,
        ⟨h.next (C := C) (Q := Q) (G := fun _ => True) (.key e), rfl⟩, fun y hy => ?_⟩
      simp only [Option.none_or] at hy
      split_ifs at hy <;> cases hy
      rfl
  · exact ⟨some k, W, .of_eq rfl, ⟨h, e⟩, u⟩
theorem move_key (W : Desk R) : Wire.move C C' Cs Q key (.call .key) W = booked C Cs Q key True .key W := if_pos trivial
theorem move_held (k) (y : Move R) (hy : y ≠ .call .key) (W : Desk R) (h : Held Cs k W.book) : Leaves (Held Cs k ·.2.book) (Wire.move C C' Cs Q key y W) := by
  have opt {γ δ : Type} {P : δ → Prop} (o : Option γ) {a : Hashed R δ} {f : γ → Hashed R δ} (h : Leaves P a) (k : ∀ v, Leaves P (f v)) : Leaves P (o.elim a f) := by
    cases o; exacts [h, k _]
  have test {γ δ : Type} {P : δ → Prop} (u : Hashed R γ) {f : γ → Hashed R δ} (k : ∀ v, Leaves P (f v)) : Leaves P (u >>= f) :=
    Sampling.leaves_bind (leaves_all (P := fun _ => True) _ fun _ => trivial) fun a _ => k a
  cases y with
  | hand a x ν =>
    refine Sampling.leaves_bind (booked_held h _ (by nofun) _) fun r h => ?_
    dsimp only
    split_ifs
    swap; · exact h
    have fold (l : List (Fin p.most × Slot R)) (ν : Named R) (W : Desk R) (h : Held Cs k W.book) : Leaves (Held Cs k ·.book) (l.foldlM (fun W z =>
        (·.2) <$> booked C Cs Q key True (.commit x (nameOf x.attempts z.1 z.2) (ν.split (nameOf x.attempts z.1 z.2))) W) W) := by
      induction l generalizing W with
      | nil => exact h
      | cons z l ih => exact Sampling.leaves_bind (leaves_map (booked_held h _ (by nofun) _)) ih
    exact Sampling.leaves_bind (fold _ _ _ h) fun W h => test _ fun _ => test _ fun _ => h
  | hash => exact test _ fun _ => h
  | draw j coins => exact Sampling.leaves_bind (booked_held h _ (by nofun) _) fun r h => opt _ h fun _ => test _ fun _ => h
  | take j x w mac => simp only [Wire.move]; split_ifs <;> exact test _ fun _ => booked_held h _ (y := .take j x w) nofun _
  | list j n msg root pairs => exact booked_held h _ (y := .list j n msg root pairs 0) nofun _
  | seeds j n e => refine opt _ h fun v => ?_; dsimp only; split_ifs <;> exact test _ fun _ => booked_held h _ (y := .seeds j n e) nofun _
  | step j n y count => exact opt _ h fun v => Sampling.leaves_bind (booked_held h _ (by nofun) _) fun r h => opt _ h fun _ => test _ fun _ => h
  | respond j n i => exact Sampling.leaves_bind (booked_held h _ (by nofun) _) fun r h => opt _ h fun _ => test _ fun _ => h
  | «show» j n i k => refine opt _ h fun v => ?_; dsimp only; split_ifs <;> exact test _ fun _ => booked_held h _ (y := .show j n i) nofun _
  | call y => simp only [Wire.move]; split_ifs; exacts [booked_held h _ (fun e => hy (e ▸ rfl)) _, h]
theorem moveBy_held (ν k) (y : Move R) (hy : y ≠ .call .key) (S : Stand R) (h : Held Cs k S.1.book) :
    Leaves (Held Cs k ·.2.1.book) (Wire.moveBy ν C C' Cs Q key y S) := by
  obtain ⟨D, seen⟩ := S
  cases y with
  | hand a x y =>
    refine Sampling.leaves_bind (booked_held h _ (by nofun) _) fun r h => ?_
    dsimp only
    split_ifs
    · iterate 2 refine Sampling.leaves_bind (leaves_all (P := fun _ => True) _ fun _ => trivial) fun _ _ => ?_
      exact leaves_map (leaves_all _ fun _ => h)
    · exact h
  | _ => exact leaves_map (move_held k _ hy D h)
/-- The game's answers, on moves mv. -/
def host (mv : (y : Move R) → σ → Hashed R (y.Reply × σ)) : (y : Bytes ⊕ Move R) → σ → Hashed R (Two (fun _ => Out) Move.Reply y × σ)
  | .inl z, W => (·, W) <$> call (R := Two (fun _ => Out) Table.Val) (.inl z) | .inr y, W => mv y W
theorem move_via (ok : Fine R C Cs C') (y : Move R) (W : Desk R) (h : W.book.Local Cs) :
    (move t C C' Cs Q key y W).via (turned t C C') = (pass t C C' Cs (.inr y)).serve (host (Wire.move C C' Cs Q key)) W := by
  cases y with
  | hand a x ν =>
    have fold (f : Desk R → Fin p.most × Slot R → Hashed R (Desk R)) (l : List _) (W) :
        (l.foldlM f W).via (turned t C C') = l.foldlM (fun W z => (f W z).via (turned t C C')) W := by
      induction l generalizing W with
      | nil => rfl
      | cons z l ih => simp only [List.foldlM_cons, via_bind, ih]
    simp only [move, pass, serve_map, serve_call, host, Wire.move, via_map, via_bind, via_ite, via_pure, booked_via, fold, hand_via, macs_via, _root_.map_bind,
      apply_ite (Functor.map _), map_pure, bind_map_left, Functor.map_map]
    rfl
  | take j x w mac =>
    simp only [move, pass, serve_call, host, Wire.move, macsHold, Wire.macsHold, sub_eq_iff_eq_add]
    split_ifs <;> simp only [via_bind, via_map, via_each, via_ite, via_pure, look, via_call, turned, turn, id_map, booked_via]
  | step j n y count =>
    simp only [move, pass, serve_call, host, Wire.move, via_elim, via_bind, via_pure, via_map, booked_via]
    refine congrArg _ (funext fun v => bind_congr (booked_local h _ _ _) fun r h => ?_)
    rcases e : r.2.book.lists j n with _ | v
    · rfl
    · by_cases c : r.1 <;> simp only [Option.filter, c, decide_true, decide_false, if_true, Bool.false_eq_true, if_false, Option.elim, send_via ok h e]
  | respond j n i =>
    simp only [move, pass, serve_call, host, Wire.move, via_elim, via_bind, via_pure, via_map, booked_via]
    refine bind_congr (booked_local h _ _ _) fun r h => ?_
    rcases e : r.2.book.lists j n with _ | v
    · simp only [Option.filter_none, Option.elim_none]
    · have q := respond_via (X := Bytes) (Y := fun _ => Out) (t := t) ok h e i
      by_cases c : r.1 <;> simp only [Option.filter, c, decide_true, decide_false, if_true, Bool.false_eq_true, if_false, Option.elim]
      exact congrArg _ q
  | hash | draw | list | call =>
    simp only [move, pass, serve_call, host, Wire.move, via_elim, via_bind, via_pure, via_map, via_each, via_ite, booked_via, look, via_call, turned, turn, id_map]
  | seeds | «show» =>
    simp only [move, pass, serve_call, host, Wire.move, opening, comp_def, via_elim, via_bind, via_pure, via_map, via_each, via_ite, booked_via, look, via_call, turned, turn, id_map]
theorem moveBy_via (ok : Fine R C Cs C') (ν) (y : Move R) (S : Stand R) (h : S.1.book.Local Cs) :
    (moveBy t C C' Cs Q key ν y S).via (turned t C C') = (pass t C C' Cs (.inr y)).serve (host (Wire.moveBy ν C C' Cs Q key)) S := by
  obtain ⟨D, seen⟩ := S
  have e := move_via (t := t) (Q := Q) (key := key) ok y D h
  cases y with
  | hand a x y =>
    simp only [moveBy, pass, serve_map, serve_call, host, Wire.moveBy, via_map, via_bind, via_ite, via_pure, via_sample, booked_via, hand_via, macs_via,
      _root_.map_bind, apply_ite (Functor.map _), map_pure, bind_map_left, Functor.map_map]
    rfl
  | _ => simp only [moveBy, via_map, e, pass, serve_call, host, Wire.moveBy]
theorem move_idle (y : Move R) (W : Desk R) (h : W.book.key = none) :
    (pass t C C' Cs (.inr y)).serve (host (Wire.move C C' Cs Q key)) W = Wire.move C C' Cs Q key y W := by
  cases y with
  | hand a x ν => simp only [pass, serve_map, serve_call, host, Wire.move, booked_none h _ (y := .hand a x) nofun, pure_bind]; exact (congrArg _ (if_neg id)).trans (if_neg id).symm
  | take j x w mac =>
    simp only [pass, serve_call, host, Wire.move, Wire.macsHold, booked_none h _ (y := .take j x w) nofun]
    split_ifs <;> simp only [bind_map_left]
  | _ => exact serve_call ..
theorem moveBy_idle (ν) (y : Move R) (S : Stand R) (h : S.1.book.key = none) :
    (pass t C C' Cs (.inr y)).serve (host (Wire.moveBy ν C C' Cs Q key)) S = Wire.moveBy ν C C' Cs Q key y S := by
  obtain ⟨D, seen⟩ := S
  cases y with
  | hand a x ν =>
    simp only [pass, serve_map, serve_call, host, Wire.moveBy, booked_none h _ (y := .hand a x) nofun, pure_bind]; exact (congrArg _ (if_neg id)).trans (if_neg id).symm
  | take j x w mac => exact (serve_call ..).trans (congrArg (Functor.map _) ((serve_call ..).symm.trans (move_idle (t := t) (.take j x w mac) D h)))
  | _ => exact serve_call ..
theorem same_on {β : Type} {P : α → Prop} {c : Prog X Y α} (h : Leaves P c) {f g : α → Prog X Y β} (e : ∀ a, P a → (f a).Same (g a)) : (c >>= f).Same (c >>= g) := by
  induction c with
  | ret a => exact e a h
  | draw l k ih => exact .right (sample l) fun b => ih b (h b)
  | ask z k ih => exact .right (call z) fun b => ih b (h b)
section Join
variable {t : Public → Values R} {book : σ → Book p} {mv mv' : (y : Move R) → σ → Hashed R (y.Reply × σ)}
  (step : ∀ y s, (book s).Local Cs → (mv' y s).via (turned (t key.pub) C C') = (pass (t key.pub) C C' Cs (.inr y)).serve (host mv) s)
  (idle : ∀ y s, (book s).key = none → (pass (t key.pub) C C' Cs (.inr y)).serve (host mv) s = mv y s)
  (keep : ∀ k y, y ≠ .call .key → ∀ s, Held Cs k (book s) → Leaves (Held Cs k <| book ·.2) (mv y s))
  (keyed : ∀ k s, Held Cs k (book s) → (∀ y ∈ k, y = key.pub) →
    ∃ r s', (mv (.call .key) s).Same (pure (r, s')) ∧ Held Cs (k.or r) (book s') ∧ ∀ y ∈ k.or r, y = key.pub)
include step idle keep keyed
theorem one (y k s) (h : Held Cs k (book s)) (u : ∀ y ∈ k, y = key.pub) :
    (host mv' y s).via (turned (t key.pub) C C') = (fun r => (r.1.1, r.2)) <$> (relay C C' Cs t y k).serve (host mv) s ∧
    ∃ q, ((relay C C' Cs t y k).serve (host mv) s).Same q ∧ Leaves (fun r => Held Cs r.1.2 (book r.2) ∧ ∀ y ∈ r.1.2, y = key.pub) q := by
  by_cases hy : y = .inr (.call .key)
  · subst hy
    obtain ⟨r, s', e, v⟩ := keyed k s h u
    have e' : (relay C C' Cs t (.inr (.call .key)) k).serve (host mv) s = (fun r => ((r.1, k.or r.1), r.2)) <$> mv (.call .key) s := by
      simp only [relay, serve_map, serve_call, host]
    exact ⟨by rw [e', Functor.map_map]; exact (step _ s h.1).trans ((serve_call ..).trans (id_map _).symm),
      pure ((r, k.or r), s'), e' ▸ e.map _, v⟩
  have e : (relay C C' Cs t y k).serve (host mv) s = (fun r => ((r.1, k), r.2)) <$> (pass (t key.pub) C C' Cs y).serve (host mv) s := by
    have e : relay C C' Cs t y k = (·, k) <$> k.elim (call y) fun k => pass (t k) C C' Cs y := by
      rcases y with z | y
      · rfl
      · cases y with
        | call y => cases y <;> first | rfl | exact (hy rfl).elim
        | _ => rfl
    rw [e, serve_map]
    rcases k with _ | k
    · rcases y with z | y
      exacts [rfl, congrArg _ ((serve_call ..).trans (idle y s h.2).symm)]
    · rw [u k rfl]; rfl
  refine ⟨?_, _, .of_eq e, leaves_map ?_⟩
  · rw [e, Functor.map_map]
    rcases y with z | y
    exacts [rfl, (step y s h.1).trans (id_map _).symm]
  · rcases y with z | y
    · exact fun _ => ⟨h, u⟩
    have end' (y') (n : y' ≠ .call .key) : Leaves (fun r => Held Cs k (book r.2) ∧ ∀ y ∈ k, y = key.pub) (mv y' s) :=
      Ends.leaves_mono (keep k y' n s h) fun _ v => ⟨v, u⟩
    have same := end' y fun e => hy (congrArg _ e)
    cases y with
    | hand a x ν => simp only [pass, serve_map, serve_call, host]; exact leaves_map same
    | take j x w m => simp only [pass, serve_call, host]; exact end' (.take j x w _) nofun
    | _ => simp only [pass, serve_call, host]; exact same
theorem joined (A : Player R α) (s) (h : Held Cs none (book s)) :
    (aside Table.law (A.serve (host mv') s)).Same (aside Table.law ((shifted C C' Cs t A).serve (host mv) s)) := by
  refine .trans (aside_turn Table.law (turn (t key.pub) C C') turn_law (ρ := turned (t key.pub) C C') (fun _ => rfl) (fun _ => rfl) _ fun _ => none).symm
    (.map (.serve ?_ _ _) _)
  have all (k s) (h : Held Cs k (book s)) (u : ∀ y ∈ k, y = key.pub) :
      ((A.serve (host mv') s).via (turned (t key.pub) C C')).Same ((Prod.fst <$> A.serve (relay C C' Cs t) k).serve (host mv) s) := by
    induction A using Prog.induction_do generalizing k s with
    | hp a => rfl
    | hs γ l f ih =>
      simp only [serve_seq, serve_sample, via_bind, via_map, via_sample, _root_.map_bind, bind_map_left]
      exact .right _ fun b => ih b k s h u
    | hc y f ih =>
      obtain ⟨e, q, e', v⟩ := one step idle keep keyed y k s h u
      simp only [serve_seq, serve_call, via_bind, _root_.map_bind, e, bind_map_left]
      exact (e'.left _).trans ((same_on v fun r w => ih r.1.1 r.1.2 r.2 w.1 w.2).trans (e'.left _).symm)
  exact all none s h nofun
end Join
theorem calls_shifted (t : Public → Values R) (A : Player R α) {o : Bytes ⊕ Move R → Bool}
    (ho : ∀ j x w m m', o (.inr (.take j x w m)) = o (.inr (.take j x w m'))) {n} (h : Law.Calls o A n) : Law.Calls o (shifted C C' Cs t A) n := by
  refine costs_iff.1 (Costs.serve (fun y k => ?_) (costs_iff.2 h) _).map
  have one (t : Values R) (y) : Costs (fun z => (o z).toNat) (pass t C C' Cs y) (o y).toNat := by
    rcases y with y | y
    · exact Costs.call le_rfl
    · cases y with
      | hand a x ν => exact (Costs.call le_rfl).map
      | take j x w m => exact Costs.call (by rw [ho])
      | _ => exact Costs.call le_rfl
  have two (y) : Costs (fun z => (o z).toNat) ((·, k) <$> k.elim (call y) fun k => pass (t k) C C' Cs y) (o y).toNat := by
    cases k
    exacts [(Costs.call le_rfl).map, (one _ y).map]
  rcases y with y | y
  · exact two _
  · cases y with
    | call y => cases y <;> first | exact two _ | exact (Costs.call le_rfl).map
    | _ => exact two _
theorem shifts_hold : Shifts := fun p R C C' Cs Q ok => by
  refine ⟨fun t A => ?_, fun W t ν start A => ?_, fun _ t A _ _ _ _ _ c => ⟨calls_shifted t A (fun _ _ _ _ _ => rfl) c.1,
    calls_shifted t A (fun _ _ _ _ _ => rfl) c.2.1, calls_shifted t A (fun _ _ _ _ _ => rfl) c.2.2.1, calls_shifted t A (fun _ _ _ _ _ => rfl) c.2.2.2.1,
    calls_shifted t A (fun _ _ _ _ _ => rfl) c.2.2.2.2⟩⟩
  all_goals rw [← World.rom_pr, ← World.rom_pr]
  · refine Prog.Same.pr (.right _ fun key => .left ?_ _) _
    refine .trans (.of_eq ?_) (.trans (joined (t := t) (book := Desk.book) (move_via (Q := Q) (key := key) ok) move_idle move_held
      (fun _ W h u => move_key (C := C) (C' := C') (Q := Q) (key := key) W ▸ booked_key h u) A ⟨{}, fun _ => none, {}⟩ ⟨.first, rfl⟩) (.of_eq ?_)) <;> (congr 2; funext z W; cases z <;> rfl)
  · refine Prog.Same.pr (.right _ fun y => .left ?_ _) _
    refine .trans (.of_eq ?_) (.trans (joined (t := t y.2) (book := fun S : Stand R => S.1.book) (moveBy_via (Q := Q) (key := y.1) ok ν) (moveBy_idle ν)
      (moveBy_held ν) (fun _ S h u => let ⟨r, D, e, v⟩ := booked_key (C := C) (Q := Q) (key := y.1) h u
        ⟨r, (D, S.2), ((Prog.Same.of_eq (move_key (C' := C') S.1)).trans e).map fun r => (r.1, r.2, S.2), v⟩) (A y.2)
      (⟨{}, fun _ => none, {}⟩, fun _ => none) ⟨.first, rfl⟩) (.of_eq ?_)) <;> (congr 2; funext z W; cases z <;> rfl)
end LargeFew.Wire.Known
