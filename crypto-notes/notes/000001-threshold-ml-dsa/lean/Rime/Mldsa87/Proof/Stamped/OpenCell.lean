import Rime.Mldsa87.Proof.Stamped.OpenOver
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.Share.Hop
open Classical Common
open Function hiding eval
open Shared.Games Shared.GamesRime
open Rime.Mldsa87.Stamped (Req Batch)
variable {ρ : Row} {W : World ρ.n} {Q Z α β τ : Type} {R : Q → Type} {V : Z → Type}

def Spare (own : Z → Prop) (S : Set Z) (T T' : Tab V) : Prop := (∀ c, ¬ own c → T c = T' c) ∧ ∀ c ∈ S, own c ∧ T' c = none
variable {ν : (z : Z) → PMF (V z)} {own : Z → Prop} {S S' : Set Z} {T T' : Tab V}
theorem Spare.mono (h : Spare own S T T') (s : S' ⊆ S) : Spare own S' T T' := ⟨h.1, fun c m => h.2 c (s m)⟩
theorem Spare.read (h : Spare own S T T') {c : Z} (hc : ¬ own c) :
    Tied (fun a b => a.1 = b.1 ∧ Spare own S a.2 b.2) (lazyT ν (call c) T) (lazyT ν (call c) T') := by
  unfold call
  cases e : T c with
  | some v => rw [lazyT_ask_some _ e, lazyT_ask_some _ ((h.1 c hc).symm.trans e)]; exact .pure ⟨rfl, h⟩
  | none =>
    rw [lazyT_ask_none _ e, lazyT_ask_none _ ((h.1 c hc).symm.trans e)]
    refine .draw _ fun v _ => .pure ⟨rfl, fun d hd => ?_, fun d m => ⟨(h.2 d m).1, ?_⟩⟩
    · by_cases x : d = c
      · subst x; simp only [update_self]
      · simp only [update_of_ne x]; exact h.1 d hd
    · simp only; rw [update_of_ne fun x : d = c => hc (x ▸ (h.2 d m).1)]; exact (h.2 d m).2
theorem Spare.draw (h : Spare own S T T') {c : Z} (hc : c ∈ S) :
    Tied (fun a b => a = b.1 ∧ Spare own (S \ {c}) T b.2) (ν c) (lazyT ν (call c) T') := by
  unfold call
  rw [lazyT_ask_none _ (h.2 c hc).2, ← PMF.bind_pure (ν c)]
  conv => enter [3]; rw [PMF.bind_pure]
  refine .draw _ fun v _ => .pure ⟨rfl, fun d hd => ?_, fun d m => ⟨(h.2 d m.1).1, ?_⟩⟩
  · simp only; rw [update_of_ne fun x : d = c => hd (x ▸ (h.2 c hc).1)]; exact h.1 d hd
  · simp only; rw [update_of_ne m.2]; exact (h.2 d m.1).2
variable {k k' : (y : Q) → τ → Prog Z V (R y × τ)} {bad : Q → Bool}
def Calm (own : Z → Prop) (bad : Q → Bool) (k : (y : Q) → τ → Prog Z V (R y × τ)) (t : τ) : Prop := ∀ y, bad y = false →
  (∃ v, k y t = .ret (v, t)) ∨ ∃ c, ¬ own c ∧ ∃ φ : V c → R y, k y t = .ask c fun v => .ret (φ v, t)
theorem calm_tied {t : τ} (c : Calm own bad k t) (e : ∀ y, bad y = false → k' y t = k y t) {p : Prog Q R α} (n : Law.Calls bad p 0)
    (h : Spare own S T T') : Tied (fun a b => a.1 = b.1 ∧ a.2.1 = t ∧ b.2.1 = t ∧ Spare own S a.2.2 b.2.2)
      (lawWith (lazyBy ν k) p (t, T)) (lawWith (lazyBy ν k') p (t, T')) := by
  induction p generalizing T T' with
  | ret a => exact .pure ⟨rfl, rfl, rfl, h⟩
  | draw q f ih => exact .draw q fun b m => ih b (n b m) h
  | ask y f ih =>
    have b : bad y = false := by have := n.1; cases h : bad y <;> simp_all
    have : Tied (fun a b => a.1 = b.1 ∧ a.2.1 = t ∧ b.2.1 = t ∧ Spare own S a.2.2 b.2.2) (lazyBy ν k y (t, T)) (lazyBy ν k' y (t, T')) := by
      unfold lazyBy
      rw [e y b]
      rcases c y b with ⟨v, x⟩ | ⟨z, hz, φ, x⟩ <;> rw [x]
      · exact Tied.map (r := fun a b => a.1 = (v, t) ∧ b.1 = (v, t) ∧ Spare own S a.2 b.2) (.pure ⟨rfl, rfl, h⟩)
          fun a b x => ⟨by rw [x.1, x.2.1], by rw [x.1], by rw [x.2.1], x.2.2⟩
      · have m (T : Tab V) : lazyT ν (.ask z fun v => .ret (φ v, t)) T = (lazyT ν (call z) T).map fun r => ((φ r.1, t), r.2) :=
          lazyT_map (fun v => (φ v, t)) (call z) T
        rw [m, m, PMF.map_comp, PMF.map_comp]
        exact (h.read hz).map fun a b x => ⟨congrArg φ x.1, rfl, rfl, x.2⟩
    refine this.bind fun ⟨a, u, A⟩ ⟨a', u', A'⟩ ⟨e₁, e₂, e₃, x⟩ => ?_
    dsimp only at e₁ e₂ e₃ x ⊢
    rw [← e₁, e₂, e₃]
    exact ih a (Law.calls_mono (n.2 a) (Nat.sub_le ..)) x
theorem calm_fixed {t : τ} (c : Calm own bad k t) (g : (z : Z) → V z) {p : Prog Q R α} (n : Law.Calls bad p 0) (d : NoDraw p) :
    lawWith (fun y t => fixed g (k y t)) p t = .pure (eval (fun y => (eval g (k y t)).1) p, t) := by
  induction p with
  | ret a => rfl
  | draw q f ih => exact d.elim
  | ask y f ih =>
    have b : bad y = false := by have := n.1; cases h : bad y <;> simp_all
    have : fixed g (k y t) = .pure ((eval g (k y t)).1, t) := by rcases c y b with ⟨v, x⟩ | ⟨z, -, φ, x⟩ <;> rw [x] <;> rfl
    rw [lawWith, this, PMF.pure_bind]
    exact ih _ (Law.calls_mono (n.2 _) (Nat.sub_le ..)) (d _)
section
variable {τ' : Type} {H : (y : Q) → τ → PMF (R y × τ)} {H' : (y : Q) → τ' → PMF (R y × τ')} {Rel : Kept ρ W → τ → Kept ρ W → τ' → Prop}
  {low : (z : Low ρ W) → Prog Q R z.Ans} {K t t'} (h : ∀ z t t', Rel K t K t' → Read H H' Rel K K (low z) t (low z) t') (r : Rel K t K t')
include h r
theorem read_reads (s a b x) : Read H H' Rel K K (reads low s a b x) t (reads low s a b x) t' := by
  rw [← reads_via low]; exact read_via h _ t t' r
theorem read_hashes (a n b y) : Read H H' Rel K K (hashes low a n b y) t (hashes low a n b y) t' := by
  rw [← hashes_via low]; exact read_via h _ t t' r
theorem read_slots (b gid i a cms) : Read H H' Rel K K (slots low b gid i a cms) t (slots low b gid i a cms) t' := by
  rw [← slots_via low]; exact read_via h _ t t' r
end
theorem match_same {τ' : Type} {H : (y : Q) → τ → PMF (R y × τ)} {H' : (y : Q) → τ' → PMF (R y × τ')}
    {Rel : Kept ρ W → τ → Kept ρ W → τ' → Prop} {low : (z : Low ρ W) → Prog Q R z.Ans} {dig dig' μ act named}
    (eq : ∀ K t K' t', Rel K t K' t' → K = K') (read : ∀ K z t t', Rel K t K t' → Read H H' Rel K K (low z) t (low z) t')
    (keep : ∀ (K K₁ : Kept ρ W) t t', K₁.book.plans = K.book.plans → K₁.book.pads = K.book.pads → K₁.opened = K.opened →
      Rel K t K t' → Rel K₁ t K₁ t') (mask : ∀ i S a lab v, Both H H' Rel (μ i S a lab v) (μ i S a lab v)) :
    Match H H' Rel (onto low dig μ act named) (onto low dig' μ act named) := by
  refine ⟨fun x K t _ t' r => ?_, fun y K t _ t' r => ?_, fun st n K t _ t' r => ?_, mask, fun x d K t _ t' r => ?_,
    fun _ _ K t _ t' r => ?_, fun _ _ _ K t _ t' r => ?_, fun _ K t _ t' r => ?_⟩ <;> obtain rfl := eq _ _ _ _ r
  · exact read_reads (read K) r _ _ _ _
  · exact read_hashes (read K) r _ _ _ _
  · exact (read K _ t t' r).map _
  · split_ifs; exacts [keep K _ t t' rfl rfl rfl r, r]
  all_goals exact keep K _ t t' rfl rfl rfl r

variable {c : Q → Bool}
def unplanned (K : Kept ρ W) : ℕ := (Finset.univ.filter fun n => n ∉ K.book.plans.map (·.n)).card
structure Pays (c : Q → Bool) (p : KS ρ W R α) : Prop where
  run : ∀ K n, unplanned K ≤ n → Law.Spends c (p K) n fun r m => unplanned r.2 ≤ m
theorem pays_pure (a : α) : Pays c (pure a : KS ρ W R α) := ⟨fun _ _ h => h⟩
theorem pays_then {p : KS ρ W R α} {f : α → KS ρ W R β} (h : Pays c p) (h' : ∀ a, Pays c (f a)) : Pays c (p >>= f) :=
  ⟨fun K n l => Law.spends_bind.2 ((h.run K n l).imp fun r _ x => (h' r.1).run r.2 _ x)⟩
theorem pays_read {p : Kept ρ W → Prog Q R α} (h : ∀ K, Law.Calls c (p K) 0) {φ : α → β} {ψ : Kept ρ W → α → Kept ρ W}
    (e : ∀ K a, (ψ K a).book.plans = K.book.plans) : Pays c fun K => (fun a => (φ a, ψ K a)) <$> p K :=
  ⟨fun K n l => Law.spends_map.2 (Law.spends_of_calls (h K) (Nat.zero_le _) fun a m x => by
    simp only [unplanned, e] at l ⊢; omega)⟩
theorem pays_modify {f : Kept ρ W → Kept ρ W} (e : ∀ K, (f K).book.plans = K.book.plans) : Pays c (modify f : KS ρ W R Unit) :=
  ⟨fun K n l => show unplanned (f K) ≤ n by simpa only [unplanned, e] using l⟩
theorem pays_ite {b : Prop} {_ : Decidable b} {p q : KS ρ W R α} (h : Pays c p) (h' : Pays c q) : Pays c (if b then p else q) := by
  split_ifs <;> assumption
theorem pays_elim {o : Option β} {p : KS ρ W R α} {f : β → KS ρ W R α} (h : Pays c p) (h' : ∀ b, Pays c (f b)) :
    Pays c (o.elim p f) := by cases o <;> [exact h; exact h' _]
theorem pays_each {j : ℕ} {f : Fin j → KS ρ W R α} (h : ∀ i, Pays c (f i)) : Pays c (each j f) := by
  induction j with
  | zero => exact pays_pure _
  | succ j ih => exact pays_then (h 0) fun _ => pays_then (ih fun i => h i.succ) fun _ => pays_pure _
theorem pays_sample (q : PMF α) : Pays c (up (sample q) : KS ρ W R α) := pays_read (fun _ => calls_sample q) fun _ _ => rfl
structure Quiet (m : Sim ρ W R) (c : Q → Bool) : Prop where
  h : ∀ b x, Law.Calls c (m.h b x) 0
  f : ∀ b y, Law.Calls c (m.f b y) 0
  close : ∀ st n, Law.Calls c (m.close st n) 0
  plan : ∀ g i a b, Pays c (m.plan g i a b)
  shown : ∀ st a b, Law.Calls c (m.shown st a b) 0
  mask : ∀ i S a lab v, Pays c (m.mask i S a lab v)
variable {m : Sim ρ W R} (M : Quiet m c)
include M
theorem pays_look (x : Pt ρ W) : Pays c (look m x) := pays_read (fun _ => M.h _ x) fun _ _ => by split_ifs <;> rfl
theorem pays_onF (p : P α) : Pays c (onF m p) := by
  induction p with
  | ret a => exact pays_pure a
  | draw q k ih => exact ⟨fun K n l b _ => (ih b).run K n l⟩
  | ask y k ih =>
    exact pays_then (p := fun K => (fun o => (o, K.note (.f y) (B.take 64 o))) <$> m.f K.book y)
      (pays_read (φ := id) (fun _ => M.f _ y) fun _ _ => rfl) ih
theorem pays_offer : Pays c (offer m) := by unfold offer; exact pays_then (pays_sample _) fun _ => pays_look M _
theorem pays_share (i E k a ct X u j d ch) : Pays c (share m i E k a ct X u j d ch) := by
  rw [share]
  refine pays_ite (pays_then (pays_look M _) fun lab => ?_) (pays_pure _)
  generalize bare a.body j d ch _ + _ = v
  exact pays_then (f := fun z => pure (some z)) (M.mask i a.S (ct, j) lab v) fun _ => pays_pure _
theorem pays_step (g i E k room n x l) : Pays c (step m g i E k room n x l) := by
  cases x with
  | offer => rw [step]; exact pays_ite (pays_then (pays_offer M) fun _ => pays_pure _) (pays_pure _)
  | commit u salt S =>
    rw [step]
    split_ifs
    · exact pays_then (pays_sample _) fun _ => pays_elim (pays_pure _) fun _ => pays_then (pays_read (fun _ => M.close ..) fun _ _ => rfl)
        fun _ => pays_then (pays_modify fun _ => rfl) fun _ => pays_then (pays_offer M) fun _ => pays_pure _
    · exact pays_pure _
  | bind u cms total =>
    rw [step]
    split
    · refine pays_ite (pays_ite (pays_then (M.plan ..) fun _ => pays_then ⟨fun _ _ l => l⟩ fun _ => ?_) (pays_pure _)) (pays_pure _)
      exact pays_then (pays_read (fun _ => M.shown ..) fun _ _ => rfl) fun _ => pays_then (pays_modify fun _ => rfl) fun _ => pays_pure _
    · exact pays_pure _
  | sign u sd ctr ctx msg =>
    rw [step]
    split
    · refine pays_ite (pays_then (pays_each fun _ => pays_ite (pays_look M _) (pays_pure _)) fun _ => pays_ite ?_ (pays_pure _))
        (pays_pure _)
      refine pays_then (pays_look M _) fun _ => pays_then (pays_onF M _) fun _ => pays_then (pays_look M _) fun _ => ?_
      refine pays_then (pays_modify fun _ => rfl) fun _ => pays_ite ?_ (pays_pure _)
      refine pays_then (pays_each fun _ => pays_look M _) fun _ => pays_ite (pays_then (pays_sample _) fun _ => ?_) (pays_pure _)
      refine pays_ite (pays_pure _) (pays_then ?_ fun _ => pays_pure _)
      unfold answers
      exact pays_then (pays_each fun _ => pays_look M _) fun _ => pays_then (pays_onF M _) fun _ => pays_then (pays_look M _) fun _ =>
        pays_then (pays_sample _) fun _ => pays_then (pays_each fun _ => pays_elim (pays_pure _) fun _ => pays_share M ..) fun _ =>
          pays_pure _
    · exact pays_pure _
omit M in
theorem relay_budget {G : Type} {RG : G → Type} {c} {m : Sim ρ W (Two RG (Low.Ans (ρ := ρ) (W := W)))} (M : Quiet m c)
    (C' : PieceSet (Gs ρ W)) (ev sharp : Bool) (N : ℕ) : (relay C' ev sharp m).Budget isOra c (fun s _ => unplanned s.kept) N W.qC := by
  refine ⟨fun _ => Law.spends_of_calls (k := 0) calls_begin (Nat.zero_le _) fun a n l => ?_, fun x s _ o => ?_, fun a s _ => ?_⟩
  · exact le_trans ((Finset.card_filter_le ..).trans (by simp)) (show W.qC ≤ n from l)
  · change State ρ W at s
    show Law.Spends c (answer C' m x s) _ _
    cases x with
    | request i l free x =>
      rw [answer]
      split
      · exact Law.spends_map.2 ((pays_step M ..).run _ _ le_rfl)
      · exact le_rfl
    | s x => exact (o rfl).elim
    | f y => exact (o rfl).elim
    | _ => exact Law.spends_map.2 (Law.spends_of_calls (k := 0) (calls_drawn ..) (Nat.zero_le _) fun _ _ l => by simpa using l)
  · change State ρ W at s
    show Law.Calls c (final m sharp a s) _
    unfold final
    split_ifs
    · trivial
    · cases s.base.group with
      | none => trivial
      | some g => exact Law.calls_map.2 (Law.calls_iff.2 (((pays_onF M _).run _ _ le_rfl).imp fun _ _ _ => trivial))
end Rime.Mldsa87.Share.Hop
