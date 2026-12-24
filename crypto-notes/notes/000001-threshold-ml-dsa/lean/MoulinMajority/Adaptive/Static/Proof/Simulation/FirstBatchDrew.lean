-- Counterpart under static corruption: `MoulinMajority.Proof.Simulation.FirstBatchDrew`.
import MoulinMajority.Adaptive.Static.Proof.Packed.SizeForms
import MoulinMajority.Adaptive.Static.Proof.Simulation.FirstBase
import MoulinMajority.Adaptive.Static.Proof.Simulation.FirstBatchTry
import MoulinMajority.Adaptive.Static.Proof.Simulation.LinkFirst
open Moulin Moulin.Proof.Box
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive.FirstBatch
open Classical Function Finset Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Up.Gate (boxTry addBlocks lookup_of_mem)
variable {G : Setup} {g : Oracles} {w₀ w : World G} {s : State G} {ds : List (Due G)} {p : Passed' G} {γ : Gap G} {l : List KeyState}
  {a : PrepRun G} {κ : PrepResult G} {I : SessionId G} {S : Finset (Party G)} {key : KeyInfo} {K : Size} {h : Party G} {k : KeyState} {E : Fin 32 → Pair}

def low : (Fin 3 → Fin 2960 → Twin) →+ (Fin 2816 → Fp) where
  toFun u i := (u 0 (i.castLE (by decide))).1
  map_zero' := rfl
  map_add' _ _ := rfl
theorem low_onto : Surjective low := fun m => ⟨fun _ i => (nth m i, 0), funext fun i => nth_fin m i⟩
variable (w a κ h E) in
def blocks (no n : ℕ) (hn : n ≤ 8) (z : Fin 8 → Drawn) (δ : Fin 32 → Pair) : List (ℕ × (Fin 4 → Attempt)) :=
  List.ofFn fun j : Fin n => (8 * no + j, boxTry a.transcript.task.row (fun i => offset w a κ h E (4 * j + i)) (z (j.castLE hn))
    fun i => nth δ (4 * j + i))
variable (w a κ h E) in
def simAdds (u : Fin 3 → Fin 2960 → Twin) (π : Table G) (j : Party G) : OutputShares := shiftTo a.transcript.task (w.secrets a κ) (aimR w a κ h E u) j +
  Pi.single .pad (latePad a.transcript.task π j) + Pi.single .wideMask (if j = h then 0 else 0)

variable {u : Fin 3 → Fin 2960 → Twin} {π : Table G} {wd : Fin 1301 → ℤ} {z : Fin 8 → Drawn} {δ : Fin 32 → Pair} {m : Fin 2816 → Fp}
  {v : Party G → OutputShares} {C : Crowd G} {aim : OutputShares}

theorem adds (ht : a.transcript.task = .batch S key K) (tot aim : OutputShares) (j x) : shiftTo a.transcript.task tot aim j x = vanishing key.committee j • (aim x - tot x) := by
  rw [ht]; cases x <;> rfl
theorem own_zero (ht : a.transcript.task = .batch S key K) : midOwn a.transcript.task wd = 0 := by
  rw [ht]
  funext j
  exact (congrArg _ (if_neg fun c => Bool.noConfusion c.1)).trans (Pi.single_zero _)
theorem fill_batch (ht : a.transcript.task = .batch S key K) (j y o) : fill a.transcript.task j y o = update o .key y := by rw [ht]; rfl
theorem gap_fill (ht : a.transcript.task = .batch S key K) (y B : Vals) (raw : OutputShares) (j : Party G) :
    fill a.transcript.task j (y - vanishing key.committee j • B) (raw + simAdds w a κ h E u π j) =
      fill a.transcript.task j y (raw + (w.added a κ aim π + midOwn a.transcript.task wd) j) - vanishing key.committee j • update (aim - aimR w a κ h E u) .key B := by
  funext x
  rw [fill_batch ht, fill_batch ht, own_zero ht, add_zero]
  by_cases hx : x = .key
  · subst hx
    simp only [update_self, Pi.smul_apply, Pi.sub_apply]
  · simp only [update_of_ne hx, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, World.added, simAdds, adds ht, ite_self,
      Pi.single_zero, smul_sub, latePad, add_zero]
    abel
theorem load_zero (r : Row) (y : Pair) (hm : m = low u + fun i : Fin 2816 => flat (modP y) i) :
    cut (2816, 0) (keyAndGram r y - (aimL w a κ h m z (δ + E) .keyMask - aimR w a κ h E u .keyMask)) = 0 := by
  refine funext fun i => Prod.ext ?_ (by simp [cut])
  show (if i < 2816 then (keyAndGram r y i).1 - (nth m i - if i < 2816 then (nth (u 0) i).1 else 0) else 0) = (0 : Fp)
  split_ifs with hi
  · rw [plain_low _ _ hi, nth_eq, nth_eq, dif_pos hi, dif_pos (show i < 2960 by omega), hm]
    exact sub_eq_zero.2 (add_sub_cancel_left _ _).symm
  · rfl
theorem found {no n τ : ℕ} (hn : n ≤ 8) (hb : τ / 4 < n) (old : ∀ b ∈ k.tries.blocks, b.1 < 8 * no) :
    (addBlocks k (blocks w a κ h E no n hn z δ)).tries.get (8 * no + τ / 4) (.ofNat 4 τ) = some (made w a κ h E z δ τ) := by
  have none : k.tries.blocks.lookup (8 * no + τ / 4) = none := List.lookup_eq_none_iff.2 fun b hb => by
    have := old b hb
    exact bne_iff_ne.2 (by omega)
  have found := lookup_of_mem (L := blocks w a κ h E no n hn z δ) (List.mem_ofFn.2 ⟨⟨τ / 4, hb⟩, rfl⟩) fun y hy => by
    obtain ⟨j, e⟩ := List.mem_ofFn.1 hy
    obtain rfl : j = ⟨τ / 4, hb⟩ := Fin.ext (by have := (Prod.mk.inj e).1; dsimp only at this ⊢; omega)
    exact (Prod.mk.inj e).2.symm
  show Option.map _ (List.lookup (8 * no + τ / 4) (k.tries.blocks ++ _)) = _
  rw [List.lookup_append, none, Option.none_or, found, made,
    show Fin.ofNat 8 (τ / 4) = (⟨τ / 4, hb⟩ : Fin n).castLE hn from Fin.ext (Nat.mod_eq_of_lt (by omega))]
  rfl
theorem tot_of (hG : G.Ok) (ht : a.transcript.task = .batch S key K) (ok : a.transcript.task.Ok) (no of : ℕ) (x) (h1 : x ≠ .key) (h2 : x ≠ .pad) :
    ((w.due a κ s).crowd no of (w.added a κ aim π + midOwn a.transcript.task wd)).tot x = aim x := by
  simp only [Crowd.tot, Crowd.t, Due.crowd, Transcript.after_t, Task.after_old, Task.after_f, fill_after, due_t, total_keepers hG ok]
  refine total_aimed (w := w) (κ := κ) (s := s) hG ok h2 (fun _ => by rw [ht]; rfl) fun j _ => ?_
  refine (congrFun (fill_batch ht j _ _) x).trans ((update_of_ne h1 ..).trans ?_)
  rw [own_zero ht, add_zero, Pi.add_apply, World.added, Pi.add_apply, Pi.single_eq_of_ne h2, add_zero, adds ht,
    show a.transcript.task.committee = key.committee by rw [ht]; rfl]
section
variable {w₁ : World G}
theorem whole_of (hG : G.Ok) (J : Joined g w₀ s ds p γ l) (hs : ¬ s.Split) {ds'} (R : Well w₁ g s ds')
    (crowds : w₁.crowds ds' = w₀.crowds ds ++ [C]) (ct : C.t = .batch S key K) (hk : l[key.keyNo]? = some k) {i} (hi : i < 2944) :
    (C.tot .key i).1 = (keyAndGram k.cls.row k.s i).1 := by
  obtain ⟨C₀, h₀, made, e⟩ := pin hG R hs (C := C) (by rw [crowds]; simp) (.inl ⟨K, ct⟩)
  obtain ⟨ρ, mk⟩ := made.make
  rw [crowds, List.mem_append, List.mem_singleton] at h₀
  have h₀' := h₀.resolve_right fun e => by rw [e, ct] at mk; cases mk
  have := congrArg (fun y : Vals => (y i).1) (J.make (crowd_at h₀') mk).tot
  simp only [cut, hi, if_true, made.of, boxKey, hk, Option.elim] at this
  rw [e i hi, this]
theorem quiet_of (W : Well w₀ g s ds) {ds'} (R : Well w₁ g s ds') (mem : C ∈ w₁.crowds ds') (hn : C.no = ds.length) (j d)
    (tg : s.Tagged j d) : ¬ C.Under d := fun un => by
  obtain ⟨b, hb, -, nb, -⟩ := R.tidy.has_run (crowd_at mem) tg un
  obtain ⟨C', hC', -⟩ := W.tidy.runs b hb
  have := (List.getElem?_eq_some_iff.1 hC').1
  rw [crowds_length, nb, hn] at this
  exact lt_irrefl _ this
end

theorem drew (hG : G.Ok) (W : Well w₀ g s ds) (J : Joined g w₀ s ds p γ l) (hs : ¬ s.Split) (hp : w.committed = w₀.committed)
    (ht : a.transcript.task = .batch S key K) (hk : l[key.keyNo]? = some k) (hc : k.cls.row = a.transcript.task.row) (hn : K.attempts / 4 ≤ 8)
    (hm : m = low u + fun i : Fin 2816 => flat (modP k.s) i)
    (R : Well (w.with I (w.added a κ (aimL w a κ h m z (δ + E)) π + midOwn a.transcript.task wd)) g s (ds ++ [w.due a κ s])) :
    Drew g w s a κ l (l.set key.keyNo (addBlocks k (blocks w a κ h E w.committed.length (K.attempts / 4) hn z δ)))
      (w.added a κ (aimL w a κ h m z (δ + E)) π + midOwn a.transcript.task wd) (simAdds w a κ h E u π) := by
  have lt := (List.getElem?_eq_some_iff.1 hk).1
  have len : ds.length = w.committed.length := hp ▸ W.owes.length
  have crowds := (crowds_with (I := I) (v := w.added a κ (aimL w a κ h m z (δ + E)) π + midOwn a.transcript.task wd) (D := w.due a κ s) len).trans
    (congrArg (· ++ _) (crowds_congr hp))
  have tot := tot_of (w := w) (s := s) (κ := κ) (aim := aimL w a κ h m z (δ + E)) (π := π) (wd := wd) hG ht
  have gap := gap_fill (w := w) (κ := κ) (h := h) (E := E) (u := u) (π := π) (wd := wd) (aim := aimL w a κ h m z (δ + E)) ht
  have hk' : (l.set key.keyNo (addBlocks k (blocks w a κ h E w.committed.length (K.attempts / 4) hn z δ)))[key.keyNo]? = some _ :=
    List.getElem?_set_self lt
  have wide : Widens a.transcript.task w.committed.length l (l.set key.keyNo (addBlocks k (blocks w a κ h E w.committed.length (K.attempts / 4) hn z δ))) := by
    generalize hb : blocks w a κ h E w.committed.length (K.attempts / 4) hn z δ = bl
    rw [ht]
    refine ⟨k, hk, bl, by simpa [← hb, blocks] using hn, fun b hb' => ?_, rfl⟩
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 (hb ▸ hb' : b ∈ blocks w a κ h E w.committed.length (K.attempts / 4) hn z δ)
    have := j.2
    constructor <;> dsimp only <;> omega
  have get (τ) (hb : τ / 4 < K.attempts / 4) := found (w := w) (a := a) (κ := κ) (h := h) (E := E) (z := z) (δ := δ) hn hb
    (hp ▸ (J.counted _ _ hk).blocks.1)
  generalize l.set key.keyNo (addBlocks k (blocks w a κ h E w.committed.length (K.attempts / 4) hn z δ)) = l' at hk' wide ⊢
  have box : boxKey l' key.keyNo = keyAndGram a.transcript.task.row k.s := by rw [boxKey, hk', ← hc]; rfl
  have first : ∃ aim π', ∃ y : Party G → Vals, w.added a κ (aimL w a κ h m z (δ + E)) π + midOwn a.transcript.task wd =
    w.added a κ aim π' + fun j => Pi.single .wideMask (y j) := ⟨_, π, _, rfl⟩
  generalize w.added a κ (aimL w a κ h m z (δ + E)) π + midOwn a.transcript.task wd = v at R crowds tot gap first ⊢
  have fills : ∀ j, fill a.transcript.task j ((w.due a κ s).key j - vanishing a.transcript.task.committee j • a.transcript.task.boxKey l') ((w.due a κ s).raw j + simAdds w a κ h E u π j) =
      fill a.transcript.task j ((w.due a κ s).key j) ((w.due a κ s).raw j + v j) -
        vanishing key.committee j • update (aimL w a κ h m z (δ + E) - aimR w a κ h E u) .key (boxKey l' key.keyNo) := fun j => by
    rw [show a.transcript.task.committee = key.committee by rw [ht]; rfl, show a.transcript.task.boxKey l' = boxKey l' key.keyNo by rw [ht]; rfl]
    exact gap _ _ _ j
  refine ⟨first, wide, fun j => vanishing key.committee j • update (aimL w a κ h m z (δ + E) - aimR w a κ h E u) .key (boxKey l' key.keyNo), ?_,
    fun j _ => by simpa only [Crowd.t, Due.crowd, Transcript.after_t, Task.after_home, fill_after, boxKey_after, due_t] using fills j⟩
  generalize hC : (w.due a κ s).crowd w.committed.length (w.of w.committed.length) v = C at crowds ⊢
  have ct : C.t = a.transcript.task.afterCommit := hC ▸ Transcript.after_t _
  obtain ⟨K', ta, -⟩ := Task.after_batch ht
  have cn : C.no = w.committed.length := hC ▸ rfl
  have told : C.told = κ.revealed := hC ▸ rfl
  have mem : C ∈ (w.with I v).crowds (ds ++ [w.due a κ s]) := by rw [crowds]; simp
  have ok : a.transcript.task.Ok := let ⟨_, _, _, pays⟩ := R.owes.get List.getElem?_concat_length; pays.ok
  unfold Hides
  rw [ct.trans ta]
  refine ⟨_, rfl, ?_, update_self .., fun τ hτ => ?_⟩
  · rw [update_self, update_of_ne (show Output.keyMask ≠ .key from nofun), box]
    exact load_zero _ _ hm
  · have ho : (κ.revealed τ).isSome := told ▸ Option.isSome_iff_ne_none.2 hτ
    have hK : τ < K.attempts := by
      have := (R.tidy.crowds.2 _ _ (crowd_at mem)).2.2.2.2 τ (told ▸ ho)
      rwa [ct, Task.after_tries, ht] at this
    have four := (batch_tries ok ht).2
    exact ⟨_, hk', made w a κ h E z δ τ, cn ▸ get τ (by omega), hides_try ct ho (fun x h1 h2 _ => hC ▸ tot ok _ _ x h1 h2)
      (fun i hi => hc ▸ whole_of hG J hs R crowds (ct.trans ta) hk hi) box (quiet_of W R mem (cn.trans len.symm))⟩
end MoulinMajority.Adaptive.FirstBatch
