import Graupel.Adaptive.Keygen.Proof.RoundsBack.Carries.Sheets
/-! # The pads carry the move: the key store -/
noncomputable section
namespace Graupel.Adaptive.Keygen.RoundsBack.Carry
open Classical Finset Function Common Common.Threshold
open Common.Channels (Only)
open Graupel.Keygen.Whole (Padded Public Stream)
open Graupel.Keygen.Whole.Mirror (with_left)
open Graupel.Keygen.Links (Tools Lines Peer Ring Steps signed)
open Wire (Notes note Note Vault Store reading turned)
open Wire.Laying (keeper cells only_each)
open Back.Gather (Low)
open Back.Gather.Carry (bind_one coupled_each sum_shift)
variable {Λ : Tools} {T N : ℕ} {E : Evaluator} {F : Primitives E} {U : Back.Under T N F} {P : Public} {α : Type} {o : Padded} {e : Wire.Spare}
  {C : Finset Party} {l : Party}

theorem real_eq (w : Vault Λ) (x : Wire.Laying.Asked Λ) : (w.real N (relay T N F P) C x : Lower Λ T N F _) =
    (fun r => (r.1, { w with store := r.2 })) <$> keeper N (reading (relay T N F P)) C x w.store := by
  rw [Vault.real, Wire.Laying.running_eq, serve_call]
/-- The cell of the pad that i reads with j. -/
def spot (w : Store Λ) (i j : Party) (ι : ℕ) (d : Λ.Hist) : Spot Λ :=
  turned (w.2 i) ((w.1.names i j, min i j, max i j), min i j, max i j, .pad ι d)
theorem spot_pad (w : Store Λ) (i j ι d) : IsPad (spot w i j ι d) := by unfold spot turned; split_ifs <;> trivial
theorem turned_input (O) (z : Spot Λ) : (turned O z).2 = z.2 := by unfold turned; split_ifs <;> rfl
variable (T N F) in
/-- The signed sum of the pads of i. -/
def zero (w : Store Λ) (i : Party) (ι : ℕ) (d : Λ.Hist) : Lower Λ T N F Padded := (fun y => ∑ j, signed i j (y j)) <$>
  each 128 fun j => if Peer N i j then (fun x : Lines => x.1) <$> note (.read (.inr (.inl (spot w i j ι d)))) else pure 0
theorem zero_eq (w : Store Λ) (i ι d) : (w.1.zeroShare N ∅ i ι d).via (cells (reading (relay T N F P)) (w.2 i)) = zero T N F w i ι d := by
  rw [Ring.zeroShare, Keygen.Links.among, via_map, via_each, zero]
  refine congrArg (_ <$> each 128 ·) (funext fun j => ?_)
  split_ifs
  · rw [via_map, Ring.stream, if_neg (notMem_empty j)]; exact congrArg _ (via_call ..)
  · rfl

/-! ## Calls that read no pad -/
def Padless : Wire.Laying.Asked Λ → Prop | .inr (.pad ..) | .inr (.vow ..) => False | _ => True
theorem relay_only {G : (After.Call After.ideal F T N ⊕ Stream) ⊕ Note Λ → Prop}
    (g : ∀ x, (∀ i, x ≠ .inl (.inl (.inl (.corrupt i)))) → G (.inl x)) (z : Ask) :
    Only G ((relay T N F P z).via fun x => call (R := Two (Two (After.Reply After.ideal F T N) Stream.Ans) (Note.Ans Λ)) (.inl x)) := by
  rcases z with z | (ω | ω | ω)
  · exact ⟨g _ nofun, fun _ => trivial⟩
  all_goals
    simp only [relay]
    split_ifs
    exacts [trivial, ⟨g _ nofun, fun _ => trivial⟩]
theorem keeper_only {G : (After.Call After.ideal F T N ⊕ Stream) ⊕ Note Λ → Prop} (S : Spot Λ → Prop)
    (g : ∀ x, (∀ i, x ≠ .inl (.inl (.inl (.corrupt i)))) → G (.inl x)) (g₁ : ∀ z, G (.inr (.read (.inl z))))
    (g₂ : ∀ z, G (.inr (.read (.inr (.inr z))))) (g₃ : ∀ c, S c → G (.inr (.read (.inr (.inl c))))) (x : Wire.Laying.Asked Λ)
    (s : ∀ c, ¬ IsPad c ∨ ¬ Padless x → S c) (w : Store Λ) : Only G (keeper N (reading (relay T N F P)) C x w) := by
  rcases x with (z | z) | x
  · exact .map _ (relay_only g _)
  · exact .map _ (relay_only g _)
  let G' : Keygen.Links.Public ⊕ Wire.Secret Λ → Prop := Sum.elim (fun _ => True) (Sum.elim (fun z => ∀ O, S (turned O z)) fun _ => True)
  refine .map _ (Only.via (G' := G') ?_ ?_)
  · rintro (((z | z) | z) | z | z) u
    exacts [relay_only g _, relay_only g _, ⟨g₁ _, fun _ => trivial⟩, ⟨g₃ _ (u _), fun _ => trivial⟩, ⟨g₂ _, fun _ => trivial⟩]
  have st (i j y) (u : ∀ n O, S (turned O (n, y))) : Only G' (w.1.stream ∅ i j y) := by
    unfold Ring.stream; split_ifs; exacts [trivial, ⟨u _, fun _ => trivial⟩]
  have far {y : Keygen.Links.Input Λ.Name Λ.Hist} (u : ∀ n, ¬ IsPad (Λ := Λ) (n, y)) (n O) : S (turned O (n, y)) :=
    s _ (.inl (by unfold turned; split_ifs <;> exact u _))
  have zs (u : ¬ Padless (.inr x)) (i ι d) : Only G' (w.1.zeroShare N ∅ i ι d) :=
    .map _ (only_each fun j => by split_ifs; exacts [.map _ (st _ _ _ fun _ _ => s _ (.inr u)), trivial])
  cases x with
  | link | reveal => trivial
  | pad => exact .map _ (zs id ..)
  | tag | test | encrypt | decrypt | stored => exact .map _ (st _ _ _ (far fun _ => id))
  | point => exact .map _ (st _ _ _ (far fun _ => by split_ifs <;> exact id))
  | masks | errors | coinKey => exact ⟨trivial, fun _ => trivial⟩
  | G => exact ⟨trivial, fun _ => trivial⟩
  | vow i d y =>
    rw [Ring.answer]; split
    · trivial
    · exact (zs id ..).bind fun _ => ⟨trivial, fun _ => ⟨trivial, fun _ => trivial⟩⟩
theorem real_plain {x : Wire.Laying.Asked Λ} (p : Padless x) (w : Vault Λ) : Only Plain (w.real N (relay T N F P) C x : Lower Λ T N F _) := by
  rw [real_eq]
  exact .map _ (keeper_only (¬ IsPad ·) (fun _ => id) (fun _ => trivial) (fun _ => trivial) (fun _ => id) x
    (fun c u => u.resolve_right (not_not.2 p)) _)
theorem real_calm (x : Wire.Laying.Asked Λ) (w : Vault Λ) : Only Calm (w.real N (relay T N F P) C x : Lower Λ T N F _) := by
  rw [real_eq]
  exact .map _ (keeper_only (fun _ => True) (fun _ => id) (fun _ => trivial) (fun _ => trivial) (fun _ _ => trivial) x (fun _ _ => trivial) _)
theorem cell_far (w : Vault Λ) (i j s) : ¬ IsPad (w.cell i j s) := by unfold Vault.cell turned; split_ifs <;> exact id
theorem keeping_plain {x : Wire.Laying.Asked Λ} (p : Padless x) (w : Vault Λ) : Only Plain (keeping N P o e C l x w : Lower Λ T N F _) := by
  rcases x with x | x
  · exact real_plain p w
  cases x <;> first | exact p.elim | exact real_plain p w | trivial | skip
  rw [keeping]; split_ifs
  exacts [⟨cell_far _ _ _ _, fun _ => trivial⟩, trivial]
theorem keeping_calm (x : Wire.Laying.Asked Λ) (w : Vault Λ) : Only Calm (keeping N P o e C l x w : Lower Λ T N F _) := by
  rcases x with x | x
  · exact real_calm _ w
  cases x <;> first | exact real_calm _ w | trivial | skip
  rw [keeping]; split_ifs
  exacts [⟨trivial, fun _ => trivial⟩, trivial]
theorem keeping_same {x : Wire.Laying.Asked Λ} (p : Padless x) (l' : Party) (w : Vault Λ) :
    (keeping N P o e C l x w : Lower Λ T N F _) = keeping N P o e C l' x w := by
  rcases x with x | x
  · rfl
  cases x <;> first | exact p.elim | rfl
theorem serve_plain {p : Steps Λ α} (hp : Only Padless p) (l' : Party) (w : Vault Λ) :
    Only Plain (p.serve (keeping N P o e C l) w : Lower Λ T N F _) ∧
      (p.serve (keeping N P o e C l) w : Lower Λ T N F _) = p.serve (keeping N P o e C l') w := by
  induction p generalizing w with
  | ret a => exact ⟨trivial, rfl⟩
  | draw μ k ih => exact ⟨fun b => (ih b (hp b) w).1, congrArg (Prog.draw μ) (funext fun b => (ih b (hp b) w).2)⟩
  | ask x k ih =>
    rw [Prog.ask_eq, serve_seq, serve_seq, serve_call, serve_call, keeping_same hp.1 l']
    exact ⟨(keeping_plain hp.1 w).bind fun r => (ih r.1 (hp.2 _) r.2).1, congrArg _ (funext fun r => (ih r.1 (hp.2 _) r.2).2)⟩

/-! ## What the store keeps -/
/-- The names of keys and the named peers stay, and so do the commitments of all parties but those of S. -/
def Stays (S : Party → Prop) (w w' : Vault Λ) : Prop :=
  w'.store.1.names = w.store.1.names ∧ w'.store.2 = w.store.2 ∧ ∀ j, ¬ S j → w'.store.1.vowed j = w.store.1.vowed j
def Quiet (S : Party → Prop) : Wire.Laying.Asked Λ → Prop | .inr (.link ..) => False | .inr (.vow i ..) => S i | _ => True
theorem leaves_map {Q β : Type} {R : Q → Type} {B : β → Prop} (p : Prog Q R α) {f : α → β} (e : ∀ a, B (f a)) : Leaves B (f <$> p) :=
  Hop.leaves_bind (Hop.leaves_true _) fun a _ => e a
theorem leaves_mono {Q : Type} {R : Q → Type} {A B : α → Prop} {p : Prog Q R α} (hp : Leaves A p) (e : ∀ a, A a → B a) : Leaves B p := by
  induction p with
  | ret a => exact e a hp
  | draw l k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact fun b => ih b (hp b)
theorem keeping_stays {S} {x : Wire.Laying.Asked Λ} (q : Quiet S x) (w : Vault Λ) :
    Leaves (fun r => Stays S w r.2) (keeping N P o e C l x w : Lower Λ T N F _) := by
  have real {x : Wire.Laying.Asked Λ} (q : Quiet S x) : Leaves (fun r => Stays S w r.2) (w.real N (relay T N F P) C x : Lower Λ T N F _) := by
    rw [real_eq]
    rcases x with (z | z) | x
    · rw [keeper, Functor.map_map]; exact leaves_map _ fun _ => ⟨rfl, rfl, fun _ _ => rfl⟩
    · rw [keeper, Functor.map_map]; exact leaves_map _ fun _ => ⟨rfl, rfl, fun _ _ => rfl⟩
    have ring : Leaves (fun r => r.2.names = w.store.1.names ∧ ∀ j, ¬ S j → r.2.vowed j = w.store.1.vowed j) (Ring.answer N ∅ x w.store.1) := by
      cases x <;> simp only [Ring.answer]
      case link => exact q.elim
      case vow =>
        split
        · exact ⟨rfl, fun _ _ => rfl⟩
        · exact Hop.leaves_bind (Hop.leaves_true _) fun _ _ => Hop.leaves_bind (Hop.leaves_true _) fun _ _ =>
            Hop.leaves_bind (Hop.leaves_true _) fun _ _ => ⟨rfl, fun j n => update_of_ne (by rintro rfl; exact n q) ..⟩
      case reveal => exact ⟨rfl, fun _ _ => rfl⟩
      all_goals exact leaves_map _ fun _ => ⟨rfl, fun _ _ => rfl⟩
    rw [keeper, Functor.map_map]
    refine Hop.leaves_bind (Channels.leaves_via ring _) fun r u => ⟨u.1, ?_, u.2⟩
    cases x <;> first | rfl | exact q.elim
  rcases x with x | x
  · exact real q
  cases x
  case stored => rw [keeping]; split_ifs; exacts [leaves_map _ fun _ => ⟨rfl, rfl, fun _ _ => rfl⟩, ⟨rfl, rfl, fun _ _ => rfl⟩]
  case coinKey => exact ⟨rfl, rfl, fun _ _ => rfl⟩
  case pad i ι d x => exact real (x := .inr (.pad i ι d (if i = l ∧ ι = 23 then x + o else x))) trivial
  all_goals exact real q
theorem serve_stays {S} {p : Steps Λ α} (hp : Only (Quiet S) p) (w : Vault Λ) :
    Leaves (fun r => Stays S w r.2) (p.serve (keeping N P o e C l) w : Lower Λ T N F _) := by
  induction p generalizing w with
  | ret a => exact ⟨rfl, rfl, fun _ _ => rfl⟩
  | draw μ k ih => exact fun b => ih b (hp b) w
  | ask x k ih =>
    rw [Prog.ask_eq, serve_seq, serve_call]
    exact Hop.leaves_bind (keeping_stays hp.1 w) fun r u => leaves_mono (ih r.1 (hp.2 _) r.2) fun r' v =>
      ⟨v.1.trans u.1, v.2.1.trans u.2.1, fun j n => (v.2.2 j n).trans (u.2.2 j n)⟩

/-! ## The sum of the pads -/
theorem each_holds {Q σ : Type} {R : Q → Type} {g : (x : Q) → σ → PMF (R x × σ)} : ∀ {n : ℕ} {f : Fin n → Prog Q R α} {A : Fin n → σ → Prop},
    (∀ j s, ∀ r ∈ (lawWith g (f j) s).support, A j r.2) → (∀ j k s, A j s → ∀ r ∈ (lawWith g (f k) s).support, A j r.2) →
    ∀ s, ∀ r ∈ (lawWith g (each n f) s).support, ∀ j, A j r.2
  | 0, _, _, _, _, _, _, _, j => j.elim0
  | n + 1, f, A, u, v, s, r, hr, j => by
    rw [each_succ] at hr
    obtain ⟨x, hx, hr⟩ := mem_lawWith_seq.1 hr
    obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
    rw [mem_lawWith_pure.1 hr]
    refine j.cases ?_ (each_holds (A := fun j => A j.succ) (fun j => u j.succ) (fun j k => v j.succ k.succ) _ y hy)
    have all : ∀ {m : ℕ} (f' : Fin m → Prog Q R α), (∀ k s, A 0 s → ∀ r ∈ (lawWith g (f' k) s).support, A 0 r.2) →
        ∀ s, A 0 s → ∀ r ∈ (lawWith g (each m f') s).support, A 0 r.2 := by
      intro m
      induction m with
      | zero => intro _ _ s a r hr; rw [mem_lawWith_pure.1 hr]; exact a
      | succ m ih =>
        intro f' w s a r hr
        rw [each_succ] at hr
        obtain ⟨x, hx, hr⟩ := mem_lawWith_seq.1 hr
        obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
        rw [mem_lawWith_pure.1 hr]
        exact ih _ (fun k => w k.succ) _ (w 0 s a x hx) y hy
    exact all _ (fun k => v 0 k.succ) _ (u 0 s x hx) y hy
variable {G : Spot Λ → Padded} {a b : Sheet Λ U}
theorem sum_signed (i : Party) {x x' g : Party → Padded} (e : ∀ j, x j = x' j + g j) :
    ∑ j, signed i j (x j) = ∑ j, signed i j (x' j) + ∑ j, signed i j (g j) := by
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [e j]; unfold signed; split_ifs
  exacts [rfl, neg_add ..]
theorem zero_both (w : Store Λ) (i ι d) (e : Pair G a b) :
    Coupled (fun r r' => r.1 = r'.1 + ∑ j, signed i j (if Peer N i j then G (spot w i j ι d) else 0) ∧ Pair G r.2 r'.2 ∧
        Later P (fun z => ∃ j, Peer N i j ∧ z = spot w i j ι d) b r'.2 ∧ ∀ j, Peer N i j → r'.2.1 (.inr (.inl (spot w i j ι d))) ≠ none) 1 0
      (lawWith (sheets U) (zero T N F w i ι d) a) (lawWith (sheets U) (zero T N F w i ι d) b) := by
  rw [zero, lawWith_map, lawWith_map]
  have run := coupled_each (g := sheets U) (g' := sheets U)
    (I := fun s t => Pair G s t ∧ Later P (fun z => ∃ j, Peer N i j ∧ z = spot w i j ι d) b t)
    (f := fun j : Party => if Peer N i j then (fun x : Lines => x.1) <$> note (.read (.inr (.inl (spot w i j ι d)))) else pure 0)
    (f' := fun j : Party => if Peer N i j then (fun x : Lines => x.1) <$> note (.read (.inr (.inl (spot w i j ι d)))) else pure 0)
    (Rel := fun j x x' => x = x' + if Peer N i j then G (spot w i j ι d) else 0) (fun j s t u => ?_) a b ⟨e, .refl⟩
  swap
  · split_ifs with q
    · rw [lawWith_map, lawWith_map, note, lawWith_call, lawWith_call]
      exact Coupled.map ((read_both (P := P) _ (fun _ => ⟨j, q, rfl⟩) u.1).mono
        (fun r r' v => ⟨congrArg Prod.fst v.1, v.2.1, u.2.trans v.2.2.1⟩) le_rfl le_rfl)
    · exact Coupled.pure ⟨(add_zero _).symm, u⟩
  have one (j k : Party) (s : Sheet Λ U) (r) (hr : r ∈ (lawWith (sheets U) (if Peer N i k then (fun x : Lines => x.1) <$>
      note (.read (.inr (.inl (spot w i k ι d)))) else pure 0 : Lower Λ T N F Padded) s).support)
      (u : j = k ∨ (Peer N i j → s.1 (.inr (.inl (spot w i j ι d))) ≠ none)) : Peer N i j → r.2.1 (.inr (.inl (spot w i j ι d))) ≠ none := by
    split_ifs at hr with q
    · obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr
      rw [note, lawWith_call] at hy
      rcases v : s.1 (.inr (.inl (spot w i k ι d))) with _ | x
      · rw [read_none v] at hy
        obtain ⟨x, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
        exact fun p => u.elim (fun m => by subst m; dsimp only; rw [update_self]; nofun) fun m =>
          (later_update (P := P) (S := fun _ => True) _ x fun _ _ _ => trivial).keeps _ (spot_pad ..) (m p)
      · rw [read_some v] at hy
        rw [(PMF.mem_support_pure_iff ..).1 hy]
        exact fun p => u.elim (fun m => by subst m; dsimp only; rw [v]; nofun) fun m => m p
    · rw [mem_lawWith_pure.1 hr]; exact u.elim (fun m p => (q (m ▸ p)).elim) id
  refine Coupled.map ((with_left run (each_holds (fun j s r hr => one j j s r hr (.inl rfl)) (fun j k s u r hr => one j k s r hr (.inr u)) a)).mono
    (fun r r' v => ⟨?_, v.2.2.1, v.2.2.2, fun j p => ?_⟩) le_rfl le_rfl)
  · exact sum_signed i v.2.1
  · have := v.1 j p
    rw [v.2.2.1.pairs] at this
    simpa using this
end Graupel.Adaptive.Keygen.RoundsBack.Carry
