import Refine.MoulinSealedBound.WitnessRun
import Refine.MoulinSealedBound.Proof.Transfer
import Refine.MoulinSealedBound.Proof.Bounds
import Refine.MoulinMajority.Witness.Party
import MoulinMajority.Sealed.OnBytes.Witness.RunAll
/-! # The run on bytes is a run on the code -/
noncomputable section
namespace Refine.MoulinSealedBound
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinMajority.Sealed.OnBytes Shared.Games Moulin.Proof
open MoulinMajority.Sessions (types holding)
open MoulinMajority.ByteMove.Run (Tri Sit zeros commonOf privateOf)
open Refine.Moulin (Tables Sound RoundOk Laid)
open MoulinMajority.Sealed.OnBytes.Run (flat_le common_le rd_facts wf_facts)
variable {G : Setup} {V α β : Type}

/-- Each end of a play on bytes is an end of the play on the code. -/
theorem follows {N : Setting G V} {X e store B R} (hO : ∀ i, (at' X e store N i).Opens (B i) (R i)) (hB : ∀ i, (at' X e store N i).Batches (B i) (R i))
    (hS : ∀ i, (at' X e store N i).Signs (B i) (R i)) (p : Prog (Call G V) Call.Reply α) : ∀ (w : World N) c, Rel store B R w c →
    ∀ z ∈ (fixed (tab X e) ((p.via (passed N)).serve (Model.static fun c => c.T - 1 : Model (onBytes N)).answer c)).support,
      ∃ w', (z.1, w') ∈ (lawWith (fun x w => .pure (World.move X x w)) p w).support ∧ Rel store B R w' z.2 := by
  induction p with
  | ret a => exact fun w c h z m => by cases (PMF.mem_support_pure_iff ..).1 m; exact ⟨w, (PMF.mem_support_pure_iff ..).2 rfl, h⟩
  | draw q k ih =>
    intro w c h z m
    obtain ⟨b, mb, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    obtain ⟨w', u, v⟩ := ih b w c h z m
    exact ⟨w', (PMF.mem_support_bind_iff ..).2 ⟨b, mb, u⟩, v⟩
  | ask x k ih =>
    intro w c h z m
    obtain ⟨c', e₁, h'⟩ := moved hO hB hS x h
    have e₂ : fixed (tab X e) (((Prog.ask x k).via (passed N)).serve (Model.static fun c => c.T - 1 : Model (onBytes N)).answer c) = _ :=
      (congrArg _ (Prog.serve_bind ..)).trans (Hop.fixed_bind ..)
    rw [e₂, e₁, PMF.pure_bind] at m
    obtain ⟨w', u, v⟩ := ih _ _ _ h' z m
    exact ⟨w', (PMF.mem_support_bind_iff ..).2 ⟨_, (PMF.mem_support_pure_iff ..).2 rfl, u⟩, v⟩
section
variable {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} (h : (x : Q) → Prog Q' R' (R x))
theorem via_each : ∀ (n : ℕ) (f : Fin n → Prog Q R β), (each n f).via h = each n fun i => (f i).via h
  | 0, _ => rfl
  | n + 1, f => by
    show (f 0 >>= _).via h = _ >>= _
    rw [Hop.via_bind]; congr 1; funext a
    rw [Hop.via_bind, via_each n]; rfl
theorem via_mapM (f : α → Prog Q R β) : ∀ l : List α, (l.mapM f).via h = l.mapM fun a => (f a).via h
  | [] => rfl
  | a :: l => by simp only [List.mapM_cons, Hop.via_bind, via_mapM f l]; rfl
end
theorem via_atAll (N : Setting Tri Unit) (run) {x} (h : ∀ i, Short (x i)) : (atAll run x).via (passed N) = toAll N run x := by
  rw [atAll, via_each]; congr 1; funext i
  show Prog.bind (passed N (.step i run (x i))) _ = _
  rw [passed, if_pos (h i)]
  exact congrArg (Prog.ask _) (funext fun y => by cases y <;> rfl)
theorem private_le {l : Link Tri} (ok : RoundOk l) (b j) : (privateOf l.task l.fields b (fun _ _ => []) j).length ≤ 8 * (256 * (2 ^ 32 + 32)) := by
  have one {γ : Type} (L : List γ) (u : γ → Bytes) (n : ℕ) (h : ∀ a ∈ L, (u a).length ≤ n) : (L.flatMap u).length ≤ L.length * n := by
    induction L with
    | nil => simp
    | cons a L ih =>
      rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
      have := h a (.head _); have := ih fun a m => h a (.tail _ m); omega
  refine (one _ _ (256 * (2 ^ 32 + 32)) fun f m => (one _ _ (2 ^ 32 + 32) fun i _ => ?_).trans (Nat.mul_le_mul_right _ ?_)).trans (Nat.mul_le_mul_right _ ok.few)
  · have := (ok.small f m i).2.2.2
    cases f <;> simp only [List.length_nil, List.length_append, zeros, List.length_replicate, Field.pieceAt, Field.piece] at this ⊢ <;>
      first | omega | (rw [Byte.pack_length]; omega)
  · have := (ok.senders f m).1.length_le_card
    have three : Fintype.card (Party Tri) = 3 := rfl
    unfold Field.sources; split
    · simp
    · exact (List.length_filter_le ..).trans (by omega)
theorem framed_short {l : Link Tri} (ok : RoundOk l) (b j) (h : (commonOf l.task l.fields b fun _ => zeros 64).length < 2 ^ 32) :
    (framed l.task l.fields b j).length < 2 ^ 50 := by
  have := private_le ok b j
  simp only [Sealed.OnBytes.framed, List.length_append, Byte.le_length]; omega
theorem tri_laid : Laid Tri := ⟨Witness.trio_ok 1, fun ρ => by
  by_cases h : ρ = 0
  · rw [h, Witness.trio_on_zero]; decide
  · have : Tri.members ρ = ∅ := by
      refine eq_empty_of_forall_notMem fun j m => h ?_
      have a : j.val / 3 = ρ := (mem_filter.1 m).2
      have b : j.val < 3 := j.2
      omega
    rw [this]; simp⟩
theorem via_calls (wide : System.Platform.numBits = 64) (N : Setting Tri Unit) {key : KeyInfo} (hk : key.committee = 0) {task : Bytes} (ht : task.length < 2 ^ 10) (B W)
    {r : Request (types Tri Unit)} (hr : r.msg = []) : (calls key task B W r).via (passed N) = network N key task B W r := by
  have so : Sound (Witness.tb key) := ⟨Witness.trio_ok 1, Witness.tb_ok key hk, wide⟩
  let link (n m : ℕ) : Link Tri :=
    { party := ⟨0, by decide⟩, task := Witness.tb key, parts := [], runBelow := .inl 0, first := 0, keys := 0, n := n, attempts := m, live := 1, taken := 1 }
  have batch (n) (hn : n ∈ List.range 19) (j) : (framed (Witness.tb key) ((Witness.tb key).rounds.getD n []) (B n) j).length < 2 ^ 50 :=
    have f := rd_facts hk n (List.mem_range.1 hn)
    framed_short (l := link n 0) (Refine.Moulin.roundOk_session so rfl) _ j ((common_le (.inr ⟨key, hk, rfl⟩) f.2.1).trans_lt f.1)
  have online (n) (hn : n ∈ List.range 5) (j) : (framed (Witness.tb key) ((onlineRounds (Witness.tb key) 1 1 1).getD n []) (W n) j).length < 2 ^ 50 :=
    have f := wf_facts key n (List.mem_range.1 hn)
    framed_short (l := link n 1) (Refine.Moulin.roundOk_online so rfl rfl nofun ⟨by show 1 ≤ 255; omega, by show 1 ≤ 255; omega, by show 1 ≤ 255; omega⟩) _ j ((common_le (.inr ⟨key, hk, rfl⟩) f.2.1).trans_lt f.1)
  have maps {γ δ : Type} {f g : γ → Net N δ} : ∀ {l : List γ}, (∀ a ∈ l, f a = g a) → l.mapM f = l.mapM g := by
    intro l h
    induction l with
    | nil => rfl
    | cons a l ih => rw [List.mapM_cons, List.mapM_cons, h a (.head _), ih fun a m => h a (.tail _ m)]
  unfold calls network
  simp only [Hop.via_bind, via_mapM]
  refine congrArg₂ _ (via_atAll N 0 fun _ => ht.trans (by norm_num)) (funext fun _ => congrArg₂ _ (maps fun n hn => via_atAll N 0 fun j => ?_) (funext fun a =>
    congrArg₂ _ (via_atAll N 1 fun _ => trivial) (funext fun _ => congrArg₂ _ (via_atAll N 0 fun _ => ?_) (funext fun _ =>
      congrArg₂ _ (maps fun n hn => via_atAll N 0 fun j => (online n hn j).trans (by norm_num)) (funext fun b => ?_)))))
  · have := batch n hn j; show List.length (framed (Witness.tb key) ((Witness.tb key).rounds.getD n []) (B n) j ++ _ ++ _) < _; simp only [List.length_append, zeros, List.length_replicate]; split <;> omega
  · show List.length _ < _; rw [hr]; decide +kernel
  rw [map_eq_pure_bind, map_eq_pure_bind, Hop.via_bind, Common.via_via]; rfl
theorem signs_of (online : OnlinePart) (batch : BatchPart) : SignsOnCode := fun wide => by
  have suits (N : Setting Tri Unit) (h : N.home = 0) (e : N.committee = Refine.Moulin.Witness.committeeBytes 3 0) :
      Refine.Moulin.Formed (Tri.threshold N.home) #(Tri.members N.home) N.committee := by
    rw [h, e, Witness.trio_on_zero]; exact Refine.Moulin.Witness.committee_formed (n := 3) 0 (by norm_num)
  obtain ⟨N, o, key, task, B, W, r, ⟨home, com, named, hk, ht, hr⟩, -, no, run⟩ := Run.signs_at (Refine.Moulin.Witness.committeeBytes 3 0) fun N h e =>
    (Suits.apart (N := ⟨N.driver, N.level, N.home, N.committee, fun _ => zeros 64⟩) ⟨tri_laid, suits N h e, fun _ => List.length_replicate, wide⟩ :)
  have hN : Suits N := ⟨tri_laid, suits N home com, named, wide⟩
  let X : Tables := ⟨fun f => o (.inr (.inl f)), fun z => o (.inl z), Refine.Moulin.Witness.scheme, 0, fun _ => Classical.arbitrary _, 0, 0⟩
  let e (x : Point Tri) : x.Ans := o (.inr (.inr x))
  have eo : tab X e = o := funext fun z => by rcases z with _ | _ | _ <;> rfl
  obtain ⟨z, m, words, said, budget, kept, share, σ, hσ, valid⟩ := run o ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ _ _ _ => ⟨fun _ => rfl, fun _ => rfl⟩⟩
  rw [Model.play, Hop.fixed_bind] at m
  obtain ⟨y, my, m⟩ := (PMF.mem_support_bind_iff ..).1 m
  rw [fixed_setup] at my
  have good := setup_good (N := N) _ y my
  let store (i : Sit) := (y.2.1 i).1
  have F (i) : (at' X e store N i).Good := ⟨hN, Refine.Moulin.Witness.sized, (good i).2.1, (good i).2.2⟩
  choose R hR hS using fun i => online Tri Unit _ (F i)
  choose A hO hB using fun i => batch Tri Unit _ (F i) (R i) (hR i)
  rw [← via_calls wide N hk ht B W hr, ← eo, show Tri.corrupt = ∅ from rfl, toList_empty] at m
  obtain ⟨w, mw, rel⟩ := follows (store := store) hO hB (fun i => hS i (A i)) _ ⟨⟨y.1, []⟩, store, fun _ => {}, false⟩ _ ⟨rfl, rfl, rfl, fun _ => rfl, fun i => by
    show Fixed.Mirrors _ _ {} (y.2.1 i).2
    rw [(good i).1]; exact ⟨rfl, fun _ => .none⟩⟩ z m
  refine ⟨N, X, key, task, B, W, r, hN, Refine.Moulin.Witness.sized, no, y, by rw [fixed_setup]; exact my, (z.1, w), mw, rel.sound, words, said,
    rel.log ▸ budget, rel.log ▸ kept, rel.log ▸ share, σ, hσ, ?_⟩
  rw [rel.log, ← valid]
  simp only [Model.valid, Hop.via_bind, Hop.fixed_bind, fixed_low]
  rfl
end Refine.MoulinSealedBound
