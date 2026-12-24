import Refine.MoulinSealedBound.AdaptiveMoves.Witness.Network
import MoulinMajority.Sealed.Adaptive.Moves.Witness.Main
/-! # The runs of the witness on bytes, on the code -/
noncomputable section
namespace Refine.MoulinSealedBound.AdaptiveMoves
open Classical Finset Function Common Common.Threshold Shared.Games Moulin.Proof
open MoulinMajority.Adaptive.Sealed.OnBytes.Moves MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making
open MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness (Kind bytesIn tell toEach cohortOf replying greeting turn turns falls fall acting machine fieldsAt slots piece commonIn ownIn opened points Net Ready twin born handed bornParts handedParts hashAt Apart Chosen Unfailing making moving keysOf trueKey spoiling outright)
open MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Same (upBidden)
open MoulinMajority (Fun Vals)
open MoulinMajority.Adaptive (Setup Party KeyInfo Table)
open MoulinMajority.Adaptive.Sessions (types pairOf)
open Refine.Moulin (Tables Rest upper)
open Moulin.Proof.Box (Ora Finds)
open MeasureTheory
open scoped ENNReal
variable {G : Setup} {α β : Type} {T : Site} {K : MoulinMajority.Kem} {X : Tables} {e : (x : Spot G ⊕ More G) → Two Spot.Ans More.Ans x}

theorem keyRow_congr {ρ} {i : Party G} {k k' : Party G → Dig} (h : ∀ j ∈ (G.members ρ).erase i, k j = k' j) : keyRow ρ i k = keyRow ρ i k' := by
  refine List.flatMap_congr fun p _ => ite_congr rfl (fun _ => rfl) fun n => ?_
  rcases u : ((G.members ρ).filter (G.point · = p + 1)).min with _ | j
  · rfl
  · have m := mem_filter.1 (mem_of_min u)
    exact congrArg List.ofFn (h j (mem_erase.2 ⟨fun v => n (by rw [← v, m.2]), m.1⟩))
section
variable {w : World X.K G} {z : Config (onBytes T X.K G)} (b : Beside T X e w z)
include b
theorem Beside.within {key} (h : MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness.Within key z) : Within key w := by
  rw [Within, b.log]; exact ⟨b.sound, h.1, h.2.1, h.2.2.2⟩
theorem Beside.one {i title key v κ} (h : (z.state i).2.named = [(title, key, v, κ)]) : kept (w.bench i) = [(title, key, v)] := by rw [(b.holds i).2.1, recorded, h]; rfl
theorem Beside.holding {t h x y late title key v i} (m : i ∈ G.members key.committee) (u : MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness.Holds t (spared X e) h x y late title key v z i) :
    Holding w i t title key v (trueKey X.K t (spared X e) h x y i) := by
  obtain ⟨⟨c, a, n, ev, wd, mk⟩, κ, rc, keys⟩ := u
  refine ⟨b.one rc, fun s ms => ?_, _, a, _, n, b.log ▸ MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness.read_step.2 ⟨c, ev, rfl⟩, wd, mk⟩
  have all := (b.holds i).2.2.1
  rw [rc] at all
  generalize (w.bench i).shares = l at all ms
  rcases all with _ | ⟨⟨k, e₁, e₂⟩, _ | _⟩
  cases List.mem_singleton.1 ms
  rw [e₁, (mem_filter.1 m).2]
  refine keyRow_congr fun j mj => pure_inj ((e₂ j).symm.trans ?_)
  obtain ⟨q, r, -⟩ := keys j mj
  rw [← r, MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness.pairKey, Hop.via_map]
  exact congrArg (fun o => fixed _ (Prod.fst <$> Prog.via _ (Prog.serve _ (keyOf i _ j o) _))) q
theorem Beside.made {h x F s key title c} (u : MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness.KeyMade (spared X e) h x F s key title c z) : KeyMade T X e h x F s key title c w where
  within := b.within u.within
  secret := u.secret
  stored i m := b.holding (u.secret.1 ▸ (mem_sdiff.1 m).1) (u.stored i (b.fallen ▸ m))
  fell i := ⟨(b.bad i).trans (u.fell i).1, fun n m mi one lt => let v := (u.fell i).2 n m mi one lt
    ⟨b.busy (by rw [Nat.sub_add_cancel one]; exact v.1), (b.bare i).trans v.2⟩⟩
theorem Beside.moved {h x y F key key' title title' c c'} (u : MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness.KeyMoved (spared X e) h x y F key key' title title' c c' z) : KeyMoved X e h x F y key key' title title' c c' w where
  within := ⟨b.within u.within.1, b.within u.within.2⟩
  same := u.same
  handover := b.log ▸ u.handover
  old i m := let ⟨_, v⟩ := u.old i (b.fallen ▸ m); b.one v
  new i m := b.holding (u.same.1 ▸ (mem_sdiff.1 m).1) (u.new i (b.fallen ▸ m)).2
  fell i := ⟨(b.bad i).trans (u.fell i).1, fun n m le lt => let v := (u.fell i).2 n m le lt
    ⟨fun q => b.busy (by rw [show n - 30 + 1 = n - 29 by omega]; exact v.1 q), fun q => (b.bare i).trans (v.2 q)⟩⟩
end
theorem moves_holds : MovesAcrossFalls := fun G hG g s B hs hb => by
  obtain ⟨A, key, c, sh, run⟩ := MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness.Main.movesAcrossFalls G hG g s B hs hb
  refine ⟨A, key, c, sh, fun T X hT => ⟨fun F => lower_paced ((run T X.K hT.even).1 F), fun e S h x F ch ap un bears => ?_⟩⟩
  obtain ⟨title, m, z, mz, made, next⟩ := (run T X.K hT.even).2 _ S h x F ch ap un bears
  obtain ⟨len, w, mw, b⟩ := drives (sent_making hG F) (begins hT S h x) mz made.within.2.2.1
  refine ⟨title, m, w, mw, b.made made, fun u hu un' new => ?_⟩
  obtain ⟨key', title', c', z', mz', moved⟩ := next u hu un' new
  obtain ⟨-, w', mw', b'⟩ := drives (sent_moving hG F (x := ((key, title), m)) made.secret.1 len) b mz' moved.within.1.2.2.1
  exact ⟨key', title', c', w', mw', b'.moved moved⟩
theorem allTables_holds : AllTables := fun _ K o =>
  ⟨⟨fun f => o (.inr (.inl f)), fun z => o (.inl z), K, fun _ _ => 0, fun _ => Classical.arbitrary _, fun _ _ => 0, fun _ _ => 0⟩, fun x => o (.inr (.inr x)), rfl,
    funext fun z => by rcases z with z | z | z <;> rfl⟩

/-! ## Four calls at each member -/
/-- Each kept secret comes from an encapsulation to the listed key. -/
def Sound (K : MoulinMajority.Kem) (b : Purse G) : Prop := ∀ y ∈ b.made, ∃ m, encaps (gear K G) (b.pk y.1.1) m = (y.1.2, y.2)
theorem purse_sound (i : Party G) (ω) (p : Real G α) : ∀ b : Purse G, Sound K b → Sound K (MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness.usedBy K i ω p b).2 := by
  induction p with
  | ret a => exact fun _ h => h
  | draw q k ih => exact fun b h => ih _ b h
  | ask x k ih =>
    intro b h
    rcases x with x | ⟨j, m⟩ | _
    · exact ih _ b h
    · exact ih _ { b with made := b.made ++ [((j, _), _)] } fun y u => (List.mem_append.1 u).elim (h y) fun u => by cases List.mem_singleton.1 u; exact ⟨m, rfl⟩
    · exact ih _ b h
theorem never_twice (one : ∀ y m m', (encaps (gear K G) y m).1 = (encaps (gear K G) y m').1 → (encaps (gear K G) y m).2 = (encaps (gear K G) y m').2) {o} {p : Net T K G α} {S h x z}
    (m : z ∈ MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness.outcomes o p (MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness.opening T K S h x)) : ¬ Twice (asRead z.2) := by
  have all := MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness.kept_path (I := fun g => ∀ i, Sound K (g.state i).1.2) (fun _ _ u => u) (fun g i run x u j => ?_) p _ (fun _ _ u => absurd u List.not_mem_nil) z m
  · rintro ⟨i, a, ha, b, hb, e₁, e₂⟩
    obtain ⟨n, u⟩ := all i a ha
    obtain ⟨n', v⟩ := all i b hb
    rw [← e₁] at v
    have := one _ n n' (by rw [u, v])
    rw [u, v] at this; exact e₂ this
  · by_cases q : j = i
    · subst q; simp only [update_self]; rw [MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness.stepAt_eq]; exact purse_sound _ _ _ _ (u j)
    · simp only [update_of_ne q]; exact u j
theorem spoilt_holds : Spoilt := fun G hG T X e S h x hT ap one => by
  obtain ⟨z, m, len, fl, cap, bud⟩ := MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness.Main.spoilt G hG T X.K (spared X e) S h x hT.even ap
  obtain ⟨-, w, mw, b⟩ := drives (sent_spoiling hG) (begins hT S h x) m (never_twice one m)
  exact ⟨w, mw, by rw [b.log, ← len]; exact List.length_map .., b.sound, b.fallen.trans fl, b.log ▸ cap, b.log ▸ bud⟩
end Refine.MoulinSealedBound.AdaptiveMoves
