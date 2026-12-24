import Refine.GyreHelpedBatch.Proof.Play.Hashed.CodeFrame
/-! # Rounds of signing: what is read, and what fills the table -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play.Hashed
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage Point Inp Query Table chance liftCost Lifts look chain Names signers act UnforgeableRO
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
open Polynomial hiding X
variable {c : Scene} {D : Lot c} {ω : Table c.p lock} {k k' : Notes c} {s s' : Rec c} {T T' : Tab c} {t t' : Trace c} {τ : Bool} {α : Type}
  {w : Where c} {B B' : Back c}

/-- The digest of a round. -/
def signLink (O : Oracles) (n : GyreHelped.Name) (msg : Bytes) : List (List Fq) → Bytes
  | [] => firstLink O n msg
  | x :: l => nextLink O (signLink O n msg l) x
theorem sign_linkAt {n msg l d} (h : Go D.u τ (linkAt n msg l) t d t') : d = signLink D.O n msg l := by
  have one {z t t' d} (h : Go D.u τ (digAt z) t d t') : d = ofFn (D.u (.dig z)) := by
    obtain ⟨v, g, rfl⟩ := go_map.1 h
    rw [(go_use.1 g).1]
  induction l generalizing t' d with
  | nil => exact one h
  | cons x l ih =>
    obtain ⟨d₁, t₁, g1, g2⟩ := go_bind.1 h
    obtain rfl := ih g1
    exact one g2
theorem sign_linked {n msg l d} (h : Go D.u τ (serveT (serve ω w) (linked k n msg l) B) t ((d, k'), B') t') :
    B' = B ∧ d = signLink D.O n msg l ∧ k' = { k with seen := k'.seen } := by
  induction l generalizing t' d k' B' with
  | nil =>
    obtain ⟨v, B₁, t₁, g1, g2⟩ := serves_bind.1 h
    obtain ⟨rfl, rfl, rfl⟩ := go_hashed g1
    obtain ⟨e, rfl, rfl⟩ := serves_pure.1 g2
    cases e
    exact ⟨rfl, rfl, rfl⟩
  | cons x l ih =>
    obtain ⟨⟨d₁, k₁⟩, B₁, t₁, g1, g⟩ := serves_bind.1 h
    obtain ⟨rfl, rfl, e1⟩ := ih g1
    obtain ⟨v, B₂, t₂, g2, g3⟩ := serves_bind.1 g
    obtain ⟨rfl, rfl, rfl⟩ := go_hashed g2
    obtain ⟨e, rfl, rfl⟩ := serves_pure.1 g3
    cases e
    exact ⟨rfl, rfl, by rw [e1]⟩

/-! ## Fresh values -/
theorem sign_each' {n : ℕ} {f : Fin n → Traced c α} {P : Fin n → α → Prop} (hf : ∀ i t a t', Go D.u τ (f i) t a t' → P i a)
    {v} (h : Go D.u τ (each n f) t v t') : ∀ i, P i (v i) := by
  induction n generalizing t with
  | zero => exact fun i => i.elim0
  | succ n ih =>
    obtain ⟨a, t₁, g1, g⟩ := go_bind.1 h
    obtain ⟨u, t₂, g2, g3⟩ := go_bind.1 g
    obtain ⟨rfl, rfl⟩ := go_pure.1 g3
    exact Fin.cases (hf 0 _ _ _ g1) (ih (P := fun i => P i.succ) (fun i => hf i.succ) g2)
theorem sign_pairs {Γ : Type} [Fintype Γ] [Nonempty Γ] {r P d} {f : Stream → Γ} {v} (h : Go D.u true (pairsAt (some r) P d f) t v t') :
    ∀ a b, a < b → a ∈ P → b ∈ P → v a b = f (D.u (.hid r (.val (padInp zeroKey a b d)))) := by
  refine sign_each' (P := fun a (x : Fin c.N → Γ) => ∀ b, a < b → a ∈ P → b ∈ P → x b = f (D.u (.hid r (.val (padInp zeroKey a b d)))))
    (fun a _ _ _ g => sign_each' (P := fun b (x : Γ) => a < b → a ∈ P → b ∈ P → x = f (D.u (.hid r (.val (padInp zeroKey a b d)))))
      (fun b _ _ _ g h1 h2 h3 => ?_) g) h
  rw [if_pos ⟨h1, h2, h3⟩] at g
  obtain ⟨y, g1, rfl⟩ := go_map.1 g
  exact congrArg f ((go_fresh (s := .hid r (.val (padInp zeroKey a b d)))).1 g1 |>.1 rfl)
theorem sign_cut (d) (j : Fin c.N) (g) : cut (lockInp d j g) = 640 := by
  unfold cut; rw [if_neg (by simp only [lockInp]; decide), if_pos (show (lockInp d j g).1 = label "lock" from rfl)]
theorem sign_front {d} {j : Fin c.N} {g v} (h : Go D.u true (frontAt 640 (lockInp d j g)) t v t') :
    v = fun p : Fin 640 => D.O.values (lockInp d j g).1 (lockInp d j g).2 p := by
  rw [frontAt, dif_pos (sign_cut d j g)] at h
  obtain ⟨y, g1, rfl⟩ := go_map.1 h
  funext p
  rw [(go_fresh.1 g1).1 rfl]
  show _ = if h : p.val < 2 ^ 30 then lead (D.u (.front (lockInp d j g))) (D.u (.back (lockInp d j g))) ⟨p, h⟩ else 0
  rw [dif_pos (by have := p.2; omega), lead, dif_pos (by rw [sign_cut]; exact p.2)]
  rfl
theorem sign_num (j : Fin c.N) : number (le 4 j.val) = j := by rw [number_le, Nat.mod_eq_of_lt (by have := holder_lt j; omega)]
theorem sign_pad (S : D.Sound) {r} {a b : Fin c.N} (lt : a < b) (ha : a ∉ c.Cs) (hb : b ∉ c.Cs) (d) :
    flat (D.u (.hid r (.val (padInp zeroKey a b d)))) = padOf D r a b d := by
  have := S.hid r (.val (padInp zeroKey a b d)) (.inr a) (.inr b) (by
    simp only [pairOf, Point.inp, padInp, min_eq_left lt.le, max_eq_right lt.le]
    rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos trivial]
    simp [sign_num]) ha hb
  rw [eq_of_heq this]; rfl
theorem sign_seed (S : D.Sound) {r} {j : Fin c.N} (hj : j ∉ c.Cs) (d) :
    flat (D.u (.hid r (.val (label "draw", [zeroKey, d, le 4 j])))) = D.O.values (label "draw") [ofFn (D.key r (.inr j) (.inr j)), d, le 4 j] := by
  have := S.hid r (.val (label "draw", [zeroKey, d, le 4 j])) (.inr j) (.inr j) (by
    simp only [pairOf, Point.inp]
    rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos trivial]
    simp [sign_num]) hj hj
  rw [eq_of_heq this]; rfl

/-! ## What the rounds ask -/
/-- A new entry of the table comes from an allowed oracle, through the places of the request. -/
theorem sign_fill {ok} {P : Host c α} {a} (al : AsksOnly ok P) (h : Go D.u τ (serveT (cached w) P T) t (a, T') t') :
    ∀ x y, T' x = some y → T x = some y ∨ (T x = none ∧ ok x ∧ ∃ t₁ t₂, Go D.u τ (w.raw x) t₁ y t₂) :=
  (cached_keep (fun T₁ _ => T.Le T₁ ∧ ∀ x y, T₁ x = some y → T x = some y ∨ (T x = none ∧ ok x ∧ ∃ a b, Go D.u τ (w.raw x) a y b))
    (fun x T₁ t₁ y t₂ o e ⟨le, old⟩ g => by
      have no : T x = none := by
        rcases e' : T x with _ | v
        · rfl
        · rw [le _ _ e'] at e; cases e
      refine ⟨fun z v hz => ?_, fun z v hz => ?_⟩
      · have := le z v hz
        by_cases m : z = x
        · subst m; rw [e] at this; cases this
        · rwa [update_of_ne m]
      · by_cases m : z = x
        · subst m; rw [update_self] at hz; cases hz; exact .inr ⟨no, o, _, _, g⟩
        · rw [update_of_ne m] at hz; exact old z v hz) al ⟨.refl _, fun _ _ => .inl⟩ h).2
theorem sign_asks_each {ok} {n : ℕ} {f : Fin n → Host c α} (h : ∀ i, AsksOnly ok (f i)) : AsksOnly ok (each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact (h 0).bind fun _ => (ih fun i => h _).bind fun _ => trivial
/-- The streams of the attempt at signer `i`, or an oracle in `X`. -/
def signAsks (a : Engine.Name c.p) (i : Fin c.N) (X : Oracle c.p lock → Prop) (x : Oracle c.p lock) : Prop :=
  X x ∨ ∃ b ∈ a.1.req.senders, b ∉ c.Ch ∧ x = .stream a.1 a.2.1 b i
theorem sign_asks_share {a i X nm} : AsksOnly (signAsks a i X) (shareOf a i nm : Host c _) := by
  refine (sign_asks_each fun b => ?_).bind fun _ => trivial
  split_ifs with h1 h2
  exacts [trivial, ⟨.inr ⟨b, h1, h2, rfl⟩, fun _ => trivial⟩, trivial]
theorem sign_asks_one {a i msg} : AsksOnly (signAsks a i (· = .pad1 (a, msg))) (answer H GyreHelped.expand slots ω (.round1 a i msg) s : Host c _) := by
  simp only [answer, answerWith]
  split
  · split_ifs
    exacts [sign_asks_share.bind fun _ => ⟨.inl rfl, fun _ => trivial⟩, trivial]
  · trivial
theorem sign_asks_two {a i e msg} (hm : s.msg1 a i = some msg) :
    AsksOnly (signAsks a i (· = .pad2 (a, msg, e))) (answer H GyreHelped.expand slots ω (.round2 a i e) s : Host c _) := by
  simp only [answer, answerWith]
  split
  · rename_i h3 _
    obtain rfl := Option.some.inj (hm.symm.trans h3)
    split_ifs
    exacts [sign_asks_share.bind fun _ => ⟨.inl rfl, fun _ => trivial⟩, trivial]
  · trivial
theorem sign_asks_three {a i psi psi' g msg e} (hm : s.msg1 a i = some msg) (he : s.e2 a i = some e) :
    AsksOnly (signAsks a i fun x => x = .pad3 (a, msg, e, psi, psi') ∨ x = .g ((a, msg, e, psi, psi'), i, g))
      (answerAt g ω (.round3 a i psi psi') s) := by
  simp only [answerAt]
  split
  · rename_i h3 h4 _
    obtain rfl := Option.some.inj (hm.symm.trans h3)
    obtain rfl := Option.some.inj (he.symm.trans h4)
    split_ifs
    swap; · trivial
    refine AsksOnly.bind trivial fun _ => ?_
    split_ifs
    exacts [⟨.inl (.inr rfl), fun _ => ⟨.inl (.inl rfl), fun _ => sign_asks_share.bind fun _ => trivial⟩⟩, trivial]
  · trivial
/-- Where round 3 answers under one seed, it answers under the seed zero. -/
theorem sign_goes {a i psi psi' g v} (h : Under T (answerAt g ω (.round3 a i psi psi') s) (some v, s')) : Goes ω s a i psi psi' := by
  have leaf {β : Type} (p : Host c β) : ¬ Leaves (fun _ => False) p := by
    induction p with
    | ret _ => exact id
    | draw l f ih => exact fun h => let ⟨b, _⟩ := l.support_nonempty; ih b (h b)
    | ask x f ih => rcases x with y | x
                    · exact y.elim
                    · exact fun h => let ⟨b, _⟩ := (Raw.law x).support_nonempty; ih _ (h (cook x b))
  have back {β γ : Type} {P : γ → Prop} {f : β → Host c γ} (hf : ∀ b, ¬ Leaves P (f b)) (p : Host c β) (h : Leaves P (p >>= f)) :
      Leaves (fun _ => False) p := by
    induction p with
    | ret b => exact hf b h
    | draw l k ih => exact fun b => ih b (h b)
    | ask x k ih => exact fun b => ih b (h b)
  unfold Goes
  simp only [answerAt] at h ⊢
  split at h
  · split_ifs at h ⊢
    swap; · cases h
    obtain ⟨mu, rfl, h⟩ := under_bind.1 h
    intro L
    split_ifs at h with pass
    swap; · cases h
    change Leaves _ (ite _ _ _) at L
    rw [if_pos pass] at L
    exact leaf _ (back (fun _ L => leaf _ (back (fun _ L => leaf _ (back (fun _ L => by cases L) _ L)) _ L)) _ L)
  · cases h

/-! ## Pads -/
section Pads
variable {P : Setting} {y : HolderKey P} {C : Finset (Fin P.N)} {S : List (Fin P.N)} {O : Oracles} {d : Bytes}
theorem sign_split {Γ : Type} [AddCommGroup Γ] (hj : y.me ∈ S) (hC : y.me ∉ C) (v : Pairs P.N Γ) (ev : Γ →+ Fq) (p : ℕ)
    (h : ∀ i ∈ S, i ≠ y.me → i ∉ C → O.values (label "pad") [y.holder i, le 4 (min y.me i : Fin P.N), le 4 (max y.me i : Fin P.N), d] p =
      ev (v (min y.me i) (max y.me i))) : y.pad O S d p = ev (padsOf (S.toFinset \ C) v y.me) + y.pad O (S.filter (· ∈ C)) d p := by
  rw [← padsOf_read (mem_sdiff.2 ⟨List.mem_toFinset.2 hj, hC⟩), HolderKey.pad, HolderKey.pad, ← sum_filter_add_sum_filter_not _ (· ∉ C)]
  congr 1
  · refine sum_congr (by ext; simp; try tauto) fun i hi => ?_
    obtain ⟨h1, h2⟩ := mem_erase.1 hi
    rw [h i (List.mem_toFinset.1 (mem_sdiff.1 h2).1) h1 (mem_sdiff.1 h2).2]
  · exact sum_congr (by ext; simp; try tauto) fun _ _ => rfl
end Pads
end Refine.GyreHelpedBatch.Play.Hashed
