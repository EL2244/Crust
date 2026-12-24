import MoulinMajority.Witness.PackedCoordinator.ShowReplay
import MoulinMajority.Witness.PackedCoordinator.ShowTied
open MoulinMajority.Witness
noncomputable section
namespace MoulinMajority.Packed.CoordinatorWitness.Show
open Classical Finset Function MoulinMajority MoulinMajority.Packed MoulinMajority.Packed.Wit Shared.Games Moulin.Proof Common
variable {G : Setup} {t : Task G} {rH : ℕ → Broadcast G} {T : Table G} {δ : Row → ℕ → Pair} {i : Party G} {Δ : Vals}

theorem bind_decide (L : List Prop) : (do let a ← L; pure (decide a) : List Bool) = L.map fun a => decide a := by
  induction L with
  | nil => rfl
  | cons a L ih => simp only [List.map_cons, ← ih]; rfl

theorem findIdx_le_of {α : Type} {p : α → Bool} : ∀ {l : List α} {k : ℕ} {a : α}, l[k]? = some a → p a = true → l.findIdx p ≤ k
  | [], _, _, h, _ => by simp at h
  | b :: l, 0, a, h, hp => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h; simp [List.findIdx_cons, hp]
  | b :: l, k + 1, a, h, hp => by
    simp only [List.getElem?_cons_succ] at h
    have := findIdx_le_of h hp
    rw [List.findIdx_cons]
    cases p b <;> simp; omega

theorem differs_helper (ht : Ok t) (hh : Wit.HubOk rH) (hiC : i ∈ G.corrupt) (hiR : i ∉ t.rounders)
    (hg : Goes t (γW t rH T δ i Δ) 16) (hΔ : Δ ≠ 0) {h : RoundLog G} {v : View G} (hs : StageW t rH T δ i Δ 17 h v)
    (hk : h.streams = 0) (d₈ : ℕ → Pair) :
    h.differs t (fun _ => h.shown t (fun _ => .disclosed (h.streams i) d₈) i) i + 1 < h.rounds.length := by
  have h0 : γW t rH T δ i Δ 0 = γW t rH T δ i Δ 1 := by
    show γM t rH T (dithOf t δ) i Δ 0 = γM t rH T (dithOf t δ) i Δ 1
    rw [γM_low (show 0 ≤ 10 by omega), γM_low (show 1 ≤ 10 by omega), Wit.γOf_zero t _ T _ hh]
  have hlen := hs.len
  have hR : h.rounds.map (·.2.broadcast) = ((List.range 16).map fun m => γW t rH T δ i Δ (m + 1)) ++ [γW t rH T δ i Δ 17] := by
    have e : ((List.range 16).map fun m => γW t rH T δ i Δ (m + 1)) ++ [γW t rH T δ i Δ 17] =
        (List.range 17).map fun m => γW t rH T δ i Δ (m + 1) := by
      rw [show List.range 17 = List.range 16 ++ [16] from List.range_succ, List.map_append, List.map_singleton]
    rw [e]
    refine List.ext_getElem (by simp [hlen]) fun m h1 h2 => ?_
    obtain ⟨y, hy, hyr, -⟩ := hs.get m (by simpa [hlen] using h1)
    simp only [List.getElem_map, List.getElem_range]
    rw [(List.getElem?_eq_some_iff.1 hy).2]; exact hyr
  let d16 : Transcript G := ⟨t, ((List.range 16).map fun m => γW t rH T δ i Δ (m + 1)).reverse⟩
  have hd16 : ∀ e ≤ 16, d16.reply e = γW t rH T δ i Δ e := fun e he => by
    simp only [Transcript.reply, d16, List.reverse_reverse, List.getD_eq_getElem?_getD]
    rcases Nat.eq_zero_or_pos e with rfl | he0
    · rw [List.getElem?_map, List.getElem?_range (by omega), Option.map_some, Option.getD_some, h0]
    · rw [List.getElem?_map, List.getElem?_range (show e - 1 < 16 by omega), Option.map_some, Option.getD_some,
        Nat.sub_add_cancel he0]
  have hst := stages G t ht t.plan i d16 rfl
  have hl16 : d16.past.length = 16 := by simp [d16]
  simp only [hl16] at hst
  obtain ⟨⟨k, hk16⟩, hsent⟩ := hst.1 (by omega) ((goes_congr fun e he => hd16 e he).2 hg)
  have hgots : d16.gots = ((List.range 16).map fun m => γW t rH T δ i Δ (m + 1)).map fun r => (r, r.list) := by
    simp [Transcript.gots, d16]
  rw [hgots] at hk16 hsent
  have hrep : replayed (t.plan.party t i) (h.rounds.map (·.2.broadcast)) =
      (List.range' 1 (16 + 1)).map (sentAt t d16.reply i) := by
    rw [hR, replayed_eq hk16, hsent]
  have hb11 : (sentAt t d16.reply i 11).body (h.shown t (fun _ => .disclosed (h.streams i) d₈) i) ≠ sW t rH T δ i Δ 11 i := by
    rw [sentAt_congr i fun e he => hd16 e (by omega)]
    have hsh : h.shown t (fun _ => .disclosed (h.streams i) d₈) i =
        ⟨h.streams i, h.rounds.zipIdx.foldl (fun x y => t.receives y.2 x (y.1.2.priv i).received) 0, d₈⟩ := rfl
    rw [hsh, ← sentAt_dith hiR (γW t rH T δ i Δ) 11 _ (oW t rH T δ i Δ i).dither]
    have hg9 : Goes t (Wit.γOf t rH T (dithOf t δ)) 9 :=
      (goes_congr fun e he => (γM_low (by omega))).1 (hg.mono (by omega))
    have hfold := fold_hvW (l := h.rounds) (t := t) (rH := rH) (T := T) (δ := δ) (i := i) (Δ := Δ)
      (fun m hm y hy => by
        obtain ⟨y', hy', -, hyp⟩ := hs.get m (by rw [← hlen]; exact hm)
        rw [hy] at hy'; cases hy'; exact hyp) i 17 (by rw [hlen])
    rw [List.take_of_length_le (by rw [hlen])] at hfold
    have hC : (sentAt t (γW t rH T δ i Δ) i 11).body
        { streams := h.streams i, received := h.rounds.zipIdx.foldl (fun x y => t.receives y.2 x (y.1.2.priv i).received) 0,
          dither := (oW t rH T δ i Δ i).dither } = (sentAt t (γW t rH T δ i Δ) i 11).body (oW t rH T δ i Δ i) := by
      refine causal G t ht _ i 11 _ _ (hg.mono (by omega)) ?_ (fun _ => rfl) (fun b x hx => ?_)
      · rw [hk]
        show (0 : Party G → PairStreams × PairStreams) = (oM t rH T (dithOf t δ) i Δ i).streams
        rw [oM_eq ht.packed, Wit.oOf, Wit.build_keys]
        funext j; simp [own₀, honestT, hiC]; rfl
      · show (h.rounds.zipIdx.foldl (fun x y => t.receives y.2 x (y.1.2.priv i).received) 0) b i x = _
        rw [hfold, ← runK_handed_fold 17 i, runM_handed hvW_alike ht hg9 le_rfl i b]
        show _ = (oM t rH T (dithOf t δ) i Δ i).received b i x
        rw [oM_eq ht.packed]; rfl
    rw [hC]
    intro heq
    have hs11 : sW t rH T δ i Δ 11 i = { said t (γW t rH T δ i Δ) (oW t rH T δ i Δ) 11 i with
        covered := (said t (γW t rH T δ i Δ) (oW t rH T δ i Δ) 11 i).covered + Δ } := by
      simp only [sW, saidM, and_self, if_true]
    rw [hs11] at heq
    have := congrArg Message.covered heq
    simp only [said] at this
    exact hΔ (by simpa using this.symm)
  have hidx : ((List.zipWith (fun s y => s.body (h.shown t (fun _ => .disclosed (h.streams i) d₈) i) ≠ y.1 i)
      (replayed (t.plan.party t i) (h.rounds.map (·.2.broadcast))) h.rounds).tail.map fun a => decide a)[9]? = some true := by
    obtain ⟨y, hy, -, -⟩ := hs.get 10 (by omega)
    rw [List.getElem?_map, hrep, List.getElem?_tail, List.getElem?_zipWith, List.getElem?_map, List.getElem?_range' (by omega), hy]
    simp only [Option.map_some, show 1 + 1 * (9 + 1) = 11 by rfl, Option.some.injEq, decide_eq_true_eq]
    exact hb11
  have := findIdx_le_of (p := id) hidx rfl
  simp only [RoundLog.differs, bind_decide]
  rw [hlen]
  omega
end MoulinMajority.Packed.CoordinatorWitness.Show
