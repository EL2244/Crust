import Refine.MoulinHelpedSealed.Proof.WrapperBase
import Refine.MoulinHelpedSealed.Proof.ValuesAlike
/-! # The wrapper: handed tags and End -/
noncomputable section
namespace Refine.MoulinHelpedSealed
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinHelped.Sealed.OnBytes Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinHelped hiding inner
open Refine.Moulin
open MoulinHelped.Sessions (types holding Shares Room Memory)
open Refine.Helped (Tables Rest upper slice storedBytes Laid Formed part Here)
open Moulin.Proof.Box (Ora)
open Refine.Helped.Shut (Place InnerAt Shown shutAfter shutMessage shutView opened)
open Refine.Helped.Prep (sentL loadSent listedSent afterLoad afterListed keepOf passedAt poolAt lockAt)
open MoulinHelped.ByteBlame.Road.Sight (Alike Reads Outs)
open Aeneas.Std.WP
open Refine.HelpedLayer (Among Seated Waits Tested Wrapped Cuts onChannel digest closedBytes Leaves Octets)
variable {G : Setup} {V α : Type}

theorem blocks_flat {n : ℕ} : ∀ (m : ℕ) (y : Bytes), y.length = n * m → (List.range m).flatMap (fun p => List.ofFn (block n y p)) = y
  | 0, y, h => by simpa using (List.length_eq_zero_iff.1 h).symm
  | m + 1, y, h => by
    have e (p : ℕ) : block n y (p + 1) = block n (y.drop n) p := funext fun k => by
      simp only [block, List.getD_eq_getElem?_getD, List.getElem?_drop]; congr 2; ring
    have l : n ≤ y.length := by rw [h]; nlinarith
    rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    simp only [Nat.succ_eq_add_one, e]
    rw [blocks_flat m (y.drop n) (by rw [List.length_drop, h, Nat.mul_succ]; omega)]
    conv_rhs => rw [← List.take_append_drop n y]
    congr 1
    refine List.ext_getElem (by simp [l]) fun k a b => ?_
    have : k < n := by simpa using a
    simp [block, List.getElem?_eq_getElem (show k < y.length by omega)]
theorem flat_places {β γ : Type} [DecidableEq β] {l : List β} (h : l.Nodup) (f : ℕ → List γ) :
    (l.flatMap fun j => f (l.idxOf j)) = (List.range l.length).flatMap f := by
  have : l.map l.idxOf = List.range l.length := List.ext_getElem (by simp) fun k a b => by
    rw [List.getElem_map, List.getElem_range]; exact h.idxOf_getElem k (by simpa using a)
  rw [← this, List.flatMap_map]
theorem others_nodup (s : Finset (Party G)) (i) : (others s i).Nodup := Finset.sort_nodup ..
namespace Fixed
variable {F : Fixed G V} {key : KeyInfo} {v : Vals} {a : Proc G} {H : Here G} {pl : Place G} {s : sealed.party.Prepare prepare.Either}
  {BatchAt : sealed.party.Prepare prepare.Either → Proc G → Prop} {ReadyAt : moulin_helped.deposit.Ready → (ℕ → Option (Option Going)) → Proc G → Prop}
  {d : Bench G V} {p : ℕ} {e : Seat G}
theorem claims (g : F.Good) (R : HelpedLayer.Reading G) (i keys hedge) : HelpedLayer.PartyClaim R i keys hedge :=
  HelpedLayer.party_claim g.suits.wide R i keys hedge
theorem due_none : F.dueAt a = none ↔ a.depth ≤ 1 := by unfold dueAt; split <;> simp [*]
theorem batch_handed (g : F.Good) (S : Seated BatchAt ReadyAt e a) (st : e.stands = .batch s) (o : F.Outer a s) (h : F.Beside key v a H pl)
    {y : Bytes} (hy : y.length < 2 ^ 60) :
    F.Agrees BatchAt ReadyAt d p a (.handed y) (feeds F.N F.X F.i F.store d p e (.handed y)) (F.takes d.armed a (.handed y)) := by
  obtain ⟨keys, hk, am⟩ := o.seated
  have C := claims g (F.reading [] (fun _ => []) (fun _ _ => []) []) F.i keys F.store.2.2
  have hb := slice_bytes hy g.suits.wide
  have L := C.layer.handed _ _ [] s.layer _ (slice y) am.seated o.due
  have ts : ((taggers a.t a.depth).sort (· ≤ ·) ++ []).toFinset = taggers a.t a.depth := by simp
  simp only [ts] at L
  have code {u : Abort} (q : sealed.party.Layer.handed (X := F.X.ext) s.layer s.inner.early.ch (slice y) = .ok u) :
      feeds F.N F.X F.i F.store d p e (.handed y) = seatAfter d p e (heard F.N u) e.rid .dropped := by
    have := (C.batch _ (Helped.either F.X)).1.handed s (slice y)
    rw [o.sound, if_neg (by simp)] at this
    simp only [feeds, st]; exact after_ok (this.trans q) _
  have len : (slice y).val.length = y.length := by rw [← bytes_length, hb]
  by_cases c : 2 ≤ a.depth ∧ y.length = 48 * (others (taggers a.t a.depth) F.i).length
  · have wt := (h.stands.2.2.2.2.1 (by omega)).1
    obtain ⟨w, m, e1, e2⟩ := read_handed (F := F) (purpose := []) (common := fun _ => []) (own := fun _ _ => []) (listed := []) (keys := keys) (hedge := F.store.2.2) a
      (fun j => block 48 y ((others (taggers a.t a.depth) F.i).idxOf j)) h.member (fun j m => h.members j (taggers_sub _ _ m)) fun j m => hk j (taggers_sub _ _ m)
    obtain ⟨u, q, w', e3, nm⟩ := spec_imp_exists (L.2 (oldProc a) (fun j => block 48 y ((others (taggers a.t a.depth) F.i).idxOf j))
      (by rw [Ne, due_none]; omega) (o.hashes (by omega)).1.symm rfl (by
        rw [hb, old_others, flat_places (others_nodup ..) fun p => List.ofFn (block 48 y p), blocks_flat _ _ c.2]))
    rw [e2] at e3
    obtain rfl := (Prod.mk.inj (Option.some.inj e3)).1
    have tk : F.takes d.armed a (.handed y) = some (w.elim .nothing .complaint, { a with live := false }) := by
      simp only [takes, Proc.reads, runs_pure, h.stands.2.1, Bool.false_eq_true, if_false, if_pos c]
      simp only [Proc.take, h.live, not_true_eq_false, wt, c.1, and_self, if_true, if_false, e1]
    rw [code q, tk]
    cases w with
    | none => obtain rfl : u = .OutOfTurn := nm; exact agrees_drop h.stands.2.2.1 S (drops_self _) (.inl rfl)
    | some j =>
      obtain ⟨b, rfl, eb⟩ := nm
      rw [heard_complaint g (h.members j (taggers_sub _ _ (m j rfl))) eb]; exact agrees_drop h.stands.2.2.1 S (drops_self _) (.inr ⟨j, rfl⟩)
  · obtain ⟨u, q, rfl⟩ := spec_imp_exists (L.1 (by rw [due_none, len, old_others]; omega))
    have tk : F.takes d.armed a (.handed y) = some (.nothing, { a with live := false }) := by
      simp only [takes, Proc.reads, runs_pure, h.stands.2.1, Bool.false_eq_true, if_false, if_neg c, h.drop]
    rw [code q, tk]; exact agrees_drop h.stands.2.2.1 S (drops_self _) (.inl rfl)
theorem rest_ok {c : channel.Channel} {role early skew} (h : Helped.ChannelIs role early skew (Helped.Shut.bareCh c) H) : ∃ r, c.rest = .ok r :=
  let ⟨r, q, _⟩ := spec_imp_exists h.rest_spec; ⟨r, q⟩
theorem batch_stop (g : F.Good) (I : Helped.Shut.InnerClaim G F.X) (S : Seated BatchAt ReadyAt e a) (st : e.stands = .batch s) (o : F.Outer a s)
    (n : InnerAt F.X key v s.inner H pl) (h : F.Beside key v a H pl) :
    F.Agrees BatchAt ReadyAt d p a .stop (feeds F.N F.X F.i F.store d p e .stop) (F.takes d.armed a .stop) := by
  obtain ⟨keys, hk, am⟩ := o.seated
  have C := claims g (F.reading [] (fun _ => []) (fun _ _ => []) []) F.i keys F.store.2.2
  have sh := I.shown _ _ _ _ _ n
  obtain ⟨_, _, ch⟩ := sh.ch
  obtain ⟨r, hr⟩ := rest_ok ch
  obtain ⟨q, eq, hq⟩ := spec_imp_exists (I.disclose _ _ _ _ _ n)
  have D := (C.batch _ (Helped.either F.X)).1.disclose s _ [] q r am.seated o.due.1 hr eq
  have sd := h.stands
  by_cases c : ∃ k, pl = .early k
  · obtain ⟨k, rfl⟩ := c
    obtain ⟨b, er, -⟩ := h.placed
    obtain ⟨S₀, K, et⟩ := h.task
    have cnt := sh.count
    have lk : lockAt H.l.task ≤ 17 := by unfold lockAt; split <;> omega
    have dp : a.depth = H.l.n := sd.1
    have tg : taggers a.t a.depth = a.t.parties := if_neg (by have := cnt.2.1; omega)
    have pe : partners a.t F.i = a.t.partners F.i := partners_eq et
    let m := disclosure ((places a.t F.i).map (F.asks (.seeds a.source a.first))) ((partners a.t F.i).map fun j => F.asks (.runKey j a.rid))
    have em : H.seeds.flatten ++ (H.l.task.partners H.l.party).flatMap H.runs = m := by
      simp only [m, disclosure, List.flatMap_append, List.flatMap_map, er.begun.seeds, er.task, h.party, pe]
      rw [List.flatMap_congr er.runs]; rfl
    dsimp only at hq
    rw [em] at hq
    obtain ⟨z, rfl, ez⟩ := Option.map_eq_some_iff.1 hq
    have lm : m.length ≤ 64 * 64 + 64 * 128 := by
      have a1 : (places a.t F.i).length ≤ 64 := by unfold Sealed.OnBytes.places; split; exacts [(List.length_filter_le ..).trans (by simp), by simp]
      have a2 : (partners a.t F.i).length ≤ 128 := (List.length_filter_le ..).trans (by
        rw [others, length_sort]; exact (card_erase_le.trans (card_le_card h.members)).trans (g.suits.sizes h.member).2.2.1)
      simp only [m, disclosure, HelpedLayer.flat_length (fun x : Dig => x), List.length_append, List.length_map]; omega
    obtain ⟨u, eu, hu⟩ := spec_imp_exists (D fun z' hz => by cases hz; rw [← bytes_length, ez]; omega)
    rw [o.sound, if_neg (by simp), Option.map_some, ez, (o.hashes (by have := cnt.1; omega)).2, List.append_nil, tg, sort_toFinset,
      read_failed_close h.member h.members hk] at hu
    obtain ⟨x, rfl, ex⟩ := Option.map_eq_some_iff.1 hu
    have nc : ¬ (a.depth = 0 ∨ (a.memory.phases 0).isSome ∨ commits a.memory) := fun u => sd.2.2.2.2.2.1 u ⟨k, rfl⟩
    have tk : F.takes d.armed a .stop = some (.sealed (F.asks (.close .failed a.rid a.t.parties true m)), { a with live := false }) := by
      simp only [takes, Proc.reads, runs_pure, sd.2.1, Bool.false_eq_true, if_false, if_neg nc]
      simp only [Proc.take, h.live, not_true_eq_false, if_false, (sd.2.2.2.2.1 fun u => nc (.inl u)).1, if_true]
      rw [Proc.stop, if_neg fun u => nc (.inr u)]
      simp only [runs_bind, runs_want, runs_drop, m]; rw [runs_mapM]; rfl
    have : feeds F.N F.X F.i F.store d p e .stop = seatAfter d p e (.octets (bytes x.val)) e.rid .dropped := by simp only [feeds, st]; exact after_ok eu _
    rw [this, tk]
    exact agrees_step h.stands.2.2.1 ⟨S.1, S.2.2.1⟩ (by rw [printed_sealed, ex]) rfl S.2.1 fun _ => rfl
  · have : q = none := by cases pl <;> first | exact (c ⟨_, rfl⟩).elim | simpa using hq
    subst this
    obtain ⟨u, eu, hu⟩ := spec_imp_exists (D nofun)
    obtain rfl : u = none := by simpa using hu
    have tk : F.takes d.armed a .stop = some (.nothing, { a with live := false }) := by
      simp only [takes, Proc.reads, runs_pure, sd.2.1, Bool.false_eq_true, if_false, if_pos (sd.2.2.2.2.2.2 c), h.drop]
    have : feeds F.N F.X F.i F.store d p e .stop = seatAfter d p e .nothing e.rid .dropped := by simp only [feeds, st]; exact after_ok eu _
    rw [this, tk]; exact agrees_drop h.stands.2.2.1 S (drops_self _) (.inl rfl)
end Fixed
end Refine.MoulinHelpedSealed
