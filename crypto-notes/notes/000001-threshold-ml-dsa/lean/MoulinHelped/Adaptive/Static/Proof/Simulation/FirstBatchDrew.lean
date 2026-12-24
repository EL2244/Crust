-- Counterpart under static corruption: `MoulinHelped.Proof.Simulation.FirstBatchDrew`.
import MoulinHelped.Adaptive.Static.Proof.Fast.UpFirstLaw
import MoulinHelped.Adaptive.Static.Proof.Simulation.FirstBase
import MoulinHelped.Adaptive.Static.Proof.Simulation.FirstBatchTry
open Moulin Moulin.Proof.Box MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.FirstBatch
open Classical Function Finset Shared.Games Moulin.Proof Common MoulinHelped.Adaptive.Fast.First
open Moulin.Engine (nth)
open Moulin.Proof.Up.Gate (boxTry addBlocks lookup_of_mem)
variable {G : Setup} {g : Oracles} {w₀ w : World G} {s : State G} {ds : List (Due G)} {p : Passed' G} {γ : Gap G} {l : List KeyState}
  {a : PrepRun G} {κ : PrepResult G} {I : SessionId G} {S : Finset (Party G)} {key : KeyInfo} {K : Size} {h : Party G} {k : KeyState} {E : Fin 32 → Pair}

def low : (Fin 3 → Fin 5912 → Twin) →+ (Fin 2816 → Fp) where
  toFun u i := (u 0 (i.castLE (by decide))).1
  map_zero' := rfl
  map_add' _ _ := rfl
theorem low_onto : Surjective low := fun m => ⟨fun _ i => (nth m i, 0), funext fun i => nth_fin m i⟩
variable (w a κ h E) in
def blocks (no n : ℕ) (hn : n ≤ 8) (z : Fin 8 → Drawn) (δ : Fin 32 → Pair) : List (ℕ × (Fin 4 → Attempt)) :=
  List.ofFn fun j : Fin n => (8 * no + j, boxTry a.transcript.task.row (fun i => offset w a κ h E (4 * j + i)) (z (j.castLE hn))
    fun i => nth δ (4 * j + i))
variable (w a κ h E) in
def simAdds (u : Fin 3 → Fin 5912 → Twin) (π : Table G) (j : Party G) : OutputShares := shiftTo a.transcript.task (w.secrets a κ) (aimR w a κ h E u) j +
  Pi.single .pad (latePad a.transcript.task π j) + Pi.single .wideMask (if j = h then 0 else 0)

variable {u : Fin 3 → Fin 5912 → Twin} {π π' : Table G} {wd : Fin 1301 → ℤ} {z : Fin 8 → Drawn} {δ : Fin 32 → Pair} {m : Fin 2816 → Fp}
  {v : Party G → OutputShares} {C : Crowd G} {aim : OutputShares}

theorem adds (ht : a.transcript.task = .batch S key K) (tot aim : OutputShares) (j x) : shiftTo a.transcript.task tot aim j x = vanishing key.committee j • (aim x - tot x) := by
  rw [ht]; cases x <;> rfl
theorem own_zero (ht : a.transcript.task = .batch S key K) : midOwn a.transcript.task wd = 0 := by
  rw [ht]
  funext j
  exact (congrArg _ (if_neg fun c => Bool.noConfusion c.1)).trans (Pi.single_zero _)
theorem fill_batch (ht : a.transcript.task = .batch S key K) (j y o) : fill a.transcript.task j y o = update o .key (cut (2944, 1280) y) := by rw [ht]; rfl
theorem added_batch (ht : a.transcript.task = .batch S key K) (j) :
    w.added a κ aim π j = shiftTo a.transcript.task (w.secrets a κ) aim j + Pi.single .pad (latePad a.transcript.task π j) :=
  added_old (by rw [ht]; exact notMem_empty _) ..
theorem gap_fill (ht : a.transcript.task = .batch S key K) (y : Vals) {B : Vals} (hB : cut (2944, 1280) B = B) (raw : OutputShares) (j : Party G) :
    fill a.transcript.task j (y - vanishing key.committee j • B) (raw + simAdds w a κ h E u π' j) =
      fill a.transcript.task j y (raw + (w.added a κ aim π + midOwn a.transcript.task wd) j) - (vanishing key.committee j • update (aim - aimR w a κ h E u) .key B +
        Pi.single .pad (latePad a.transcript.task π j - latePad a.transcript.task π' j)) := by
  funext x
  rw [fill_batch ht, fill_batch ht, own_zero ht, add_zero]
  by_cases hx : x = .key
  · subst hx
    simp only [update_self, Pi.smul_apply, Pi.sub_apply, Pi.add_apply, Pi.single_eq_of_ne (show Output.key ≠ .pad from nofun), add_zero]
    rw [← cutL_apply, map_sub, map_smul, cutL_apply, cutL_apply, hB]
  · simp only [update_of_ne hx, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, added_batch ht, simAdds, adds ht, ite_self,
      Pi.single_zero, smul_sub, add_zero, Pi.single_sub]
    abel
theorem load_zero (r : Row) (y : Pair) (hm : m = low u + fun i : Fin 2816 => flat (modP y) i) :
    cut (2816, 0) (keyAndGram r y - (aimL w a κ h m z (δ + E) .keyMask - aimR w a κ h E u .keyMask)) = 0 := by
  refine funext fun i => Prod.ext ?_ (by simp [cut])
  show (if i < 2816 then (keyAndGram r y i).1 - (nth m i - if i < 2816 then (nth (u 0) i).1 else 0) else 0) = (0 : Fp)
  split_ifs with hi
  · rw [plain_low _ _ hi, nth_eq, nth_eq, dif_pos hi, dif_pos (show i < 5912 by omega), hm]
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
theorem point_of (ht : a.transcript.task = .batch S key K) (no of : ℕ) (j) {x} (h2 : x ≠ .pad) :
    ((w.due a κ s).crowd no of (w.added a κ aim π + midOwn a.transcript.task wd)).E j x =
      update (pointAt w a κ s aim j) .key (cut (2944, 1280) ((w.due a κ s).key j)) x := by
  simp only [Due.crowd, Transcript.after_t, fill_after, due_t, fill_batch ht]
  by_cases h1 : x = .key
  · subst h1; rw [update_self, update_self]
  · rw [update_of_ne h1, update_of_ne h1, own_zero ht, add_zero, Pi.add_apply, added_batch ht, Pi.add_apply, Pi.single_eq_of_ne h2,
      add_zero, adds ht, pointAt, show a.transcript.task.committee = key.committee by rw [ht]; rfl]
    rfl
theorem tot_of (hG : G.Ok) (ht : a.transcript.task = .batch S key K) (ok : a.transcript.task.Ok) (no of : ℕ) (x) (h1 : x ≠ .key) (h2 : x ≠ .pad) :
    ((w.due a κ s).crowd no of (w.added a κ aim π + midOwn a.transcript.task wd)).tot x = aim x := by
  have e := total_aimed (w := w) (κ := κ) (s := s) (aim := aim) hG ok (by rw [ht]; rfl) h2 fun j _ =>
    (point_of (π := π) (wd := wd) ht no of j h2).trans (update_of_ne h1 ..)
  simpa only [Crowd.tot, Crowd.t, Due.crowd, Transcript.after_t, Task.after_old, Task.after_f, due_t] using e
section
variable {w₁ : World G}
theorem whole_of (hG : G.Ok) (J : Joined g w₀ s ds p γ l) (hs : ¬ s.Torn) {ds'} (R : Well w₁ g s ds')
    (crowds : w₁.crowds ds' = w₀.crowds ds ++ [C]) (ct : C.t = .batch S key K) (hk : l[key.keyNo]? = some k) {i} (hi : i < 2944) :
    (C.tot .key i).1 = (keyAndGram k.cls.row k.s i).1 := by
  obtain ⟨C₀, h₀, made, e⟩ := pin hG R hs (C := C) (by rw [crowds]; simp) ct
  obtain ⟨ρ, mk⟩ := made.make
  rw [crowds, List.mem_append, List.mem_singleton] at h₀
  have h₀' := h₀.resolve_right fun e => by rw [e, ct] at mk; cases mk
  have := congrArg (fun y : Vals => (y i).1) (J.make (crowd_at h₀') mk).tot
  simp only [cut, hi, if_true, made.of, boxKey, hk, Option.elim] at this
  rw [e i hi, this]
theorem fits_of (hG : G.Ok) (hs : ¬ s.Torn) {ds'} (R : Well w₁ g s ds') (mem : C ∈ w₁.crowds ds') (ct : C.t = .batch S key K) :
    ∃ c : ℕ → OutputShares, ∀ j ∈ C.t.parties \ G.corrupt, ∀ x, x ≠ .pad → x ≠ .wideMask → C.E j x = curve C.t.f (c · x) (G.point j) := by
  have ok := (R.tidy.crowds.2 _ _ (crowd_at mem)).2.1
  obtain ⟨c, hc⟩ := R.fits C mem (by rw [ct])
  obtain ⟨-, home, held⟩ := Hand.holds_key R mem (.inl ⟨K, ct⟩)
  obtain ⟨u, -, hu⟩ : ∃ u, s.Anchored key.keyNo u ∧ ∀ x ∈ s.stored, x.2.1.keyNo = key.keyNo → s.SharesAgree x.2.1 u := not_not.1 fun h => hs ⟨_, h⟩
  obtain ⟨i, hi⟩ := honest_nonempty hG ok
  obtain ⟨y, hy, -⟩ := held i hi
  obtain ⟨ck, -, hk⟩ := hu _ hy rfl
  refine ⟨fun n => update (c n) .key (ck n), fun j hj x h1 h2 => ?_⟩
  by_cases e : x = .key
  · obtain ⟨y, hy, ey⟩ := held j hj
    subst e
    simp only [update_self]
    rw [ey, if_pos (by rw [ct]), Task.f, home]
    exact hk j (mem_sdiff.2 ⟨home ▸ ok.1 (mem_sdiff.1 hj).1, (mem_sdiff.1 hj).2⟩) y hy
  · simp only [update_of_ne e]
    exact hc j hj x h1 h2 e
end
theorem terms_move (hG : G.Ok) (ht : a.transcript.task = .batch S key K) (ok : a.transcript.task.Ok) (no of : ℕ) (h0 : aim .macKeys = 0) {σ : OutputShares}
    (hσ : σ .macKeys = 0 ∧ σ .pad = 0) (fit : let C := (w.due a κ s).crowd no of (w.added a κ aim 0 + midOwn a.transcript.task 0)
      ∃ c : ℕ → OutputShares, ∀ j ∈ C.t.parties \ G.corrupt, ∀ x, x ≠ .pad → x ≠ .wideMask → C.E j x = curve C.t.f (c · x) (G.point j)) :
    ∃ c : Table G, ∀ π wd, let C := (w.due a κ s).crowd no of (w.added a κ aim (π + c) + midOwn a.transcript.task wd)
      ∀ j ∈ C.t.parties \ G.corrupt, depositShare C.t j (C.pool g key) (C.E j - (vanishing key.committee j • σ +
        Pi.single .pad (latePad a.transcript.task (π + c) j - latePad a.transcript.task π j))) = depositShare C.t j (C.pool g key) (C.E j) := by
  obtain ⟨c, fit⟩ := fit
  have same (π wd j x) (hx : x ≠ .pad) : ((w.due a κ s).crowd no of (w.added a κ aim π + midOwn a.transcript.task wd)).E j x =
      ((w.due a κ s).crowd no of (w.added a κ aim 0 + midOwn a.transcript.task 0)).E j x := (point_of ht no of j hx).trans (point_of ht no of j hx).symm
  have tot := tot_of (w := w) (s := s) (κ := κ) (aim := aim) (π := 0) (wd := 0) hG ht ok no of .macKeys nofun nofun
  generalize hC : (w.due a κ s).crowd no of (w.added a κ aim 0 + midOwn a.transcript.task 0) = C₀ at fit same tot
  have ct : C₀.t = a.transcript.task.afterCommit := hC ▸ Transcript.after_t _
  obtain ⟨K', ta, -⟩ := Task.after_batch ht
  have ok' : C₀.t.Ok := ct ▸ ok.after hG
  have cb := ct.trans ta
  have hn : C₀.t.receivers = ∅ := by rw [cb]; rfl
  have home : C₀.t.committee = key.committee := by rw [cb]; rfl
  have old : C₀.t.parties = a.transcript.task.holders := ct ▸ Task.after_old _
  have c0 : c 0 .macKeys = 0 := (total_on hG ok'.1 (honest_count hG ok'.1 (f_bounds hG ok' hn).2) fun j hj =>
    fit j hj .macKeys nofun nofun).symm.trans (tot.trans h0)
  have tr : C₀.t.attempts ≤ 32 := by rw [ct, Task.after_tries, ht]; exact (batch_tries ok ht).1
  obtain ⟨y, hy⟩ := terms_shift hG ok' cb tr (C₀.pool g key) (E := C₀.E) (c := c) (fun j hj => by
    have e {x} (h1 : x ≠ Output.pad) (h2 : x ≠ .wideMask) := (fit j hj x h1 h2).trans (curve_at ..).symm
    exact ⟨e nofun nofun, e nofun nofun, fun _ => ⟨e nofun nofun, e nofun nofun, e nofun nofun⟩⟩) c0 hσ
  refine ⟨y, fun π wd => ?_⟩
  have same' := same (π + y) wd
  have ct' : ((w.due a κ s).crowd no of (w.added a κ aim (π + y) + midOwn a.transcript.task wd)).t = C₀.t := (Transcript.after_t _).trans ct.symm
  generalize (w.due a κ s).crowd no of (w.added a κ aim (π + y) + midOwn a.transcript.task wd) = C at same' ct'
  intro _ j hj
  have tt (x) (hx : x ≠ .pad) : C.tot x = C₀.tot x := by
    rw [Crowd.tot, Crowd.tot, ct']; exact total_congr fun j _ => same' j x hx
  have pool (o) : depositShare C₀.t j (C.pool g key) o = depositShare C₀.t j (C₀.pool g key) o := by
    rw [depositShare, depositShare, deposited_pool (C.pool g key) (p' := C₀.pool g key) rfl (by
      simp only [Crowd.pool, Crowd.diff, tt .key nofun, tt .keyMask nofun])]
  change j ∈ C.t.parties \ G.corrupt at hj
  show depositShare C.t j (C.pool g key) (C.E j - _) = depositShare C.t j (C.pool g key) (C.E j)
  rw [ct'] at hj ⊢
  rw [pool, pool, latePad, latePad, ← old, ← home]
  exact hy π j hj _ ⟨same' _ _ nofun, same' _ _ nofun, fun _ => ⟨same' _ _ nofun, same' _ _ nofun, same' _ _ nofun⟩⟩

theorem drew (hG : G.Ok) (W : Well w₀ g s ds) (J : Joined g w₀ s ds p γ l) (hs : ¬ s.Torn) (hp : w.committed = w₀.committed)
    (ht : a.transcript.task = .batch S key K) (hk : l[key.keyNo]? = some k) (hc : k.cls.row = a.transcript.task.row) (hn : K.attempts / 4 ≤ 8)
    (hm : m = low u + fun i : Fin 2816 => flat (modP k.s) i)
    (R : Well (w.with I (w.added a κ (aimL w a κ h m z (δ + E)) π + midOwn a.transcript.task wd)) g s (ds ++ [w.due a κ s]))
    (terms : let C := (w.due a κ s).crowd w.committed.length (w.of w.committed.length) (w.added a κ (aimL w a κ h m z (δ + E)) π + midOwn a.transcript.task wd)
      ∀ j ∈ C.t.parties \ G.corrupt, depositShare C.t j (C.pool g key) (C.E j - (vanishing key.committee j •
        update (aimL w a κ h m z (δ + E) - aimR w a κ h E u) .key (boxKey l key.keyNo) +
          Pi.single .pad (latePad a.transcript.task π j - latePad a.transcript.task π' j))) = depositShare C.t j (C.pool g key) (C.E j)) :
    Drew g w s a κ l (l.set key.keyNo (addBlocks k (blocks w a κ h E w.committed.length (K.attempts / 4) hn z δ)))
      (w.added a κ (aimL w a κ h m z (δ + E)) π + midOwn a.transcript.task wd) (simAdds w a κ h E u π') := by
  have lt := (List.getElem?_eq_some_iff.1 hk).1
  have len : ds.length = w.committed.length := hp ▸ W.owes.length
  have crowds := (crowds_with (I := I) (v := w.added a κ (aimL w a κ h m z (δ + E)) π + midOwn a.transcript.task wd) (D := w.due a κ s) len).trans
    (congrArg (· ++ _) (crowds_congr hp))
  have tot := tot_of (w := w) (s := s) (κ := κ) (aim := aimL w a κ h m z (δ + E)) (π := π) (wd := wd) hG ht
  have gap := gap_fill (w := w) (κ := κ) (h := h) (E := E) (u := u) (π := π) (π' := π') (wd := wd) (aim := aimL w a κ h m z (δ + E)) ht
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
  rw [show boxKey l key.keyNo = boxKey l' key.keyNo by rw [box, boxKey, hk, ← hc]; rfl] at terms
  have first : ∃ aim π', ∃ y : Party G → Vals, w.added a κ (aimL w a κ h m z (δ + E)) π + midOwn a.transcript.task wd =
    w.added a κ aim π' + fun j => Pi.single .wideMask (y j) := ⟨_, π, _, rfl⟩
  generalize w.added a κ (aimL w a κ h m z (δ + E)) π + midOwn a.transcript.task wd = v at R crowds tot gap first terms ⊢
  have fills : ∀ j, fill a.transcript.task j ((w.due a κ s).key j - vanishing a.transcript.task.committee j • a.transcript.task.boxKey l') ((w.due a κ s).raw j + simAdds w a κ h E u π' j) =
      fill a.transcript.task j ((w.due a κ s).key j) ((w.due a κ s).raw j + v j) -
        (vanishing key.committee j • update (aimL w a κ h m z (δ + E) - aimR w a κ h E u) .key (boxKey l' key.keyNo) +
                  Pi.single .pad (latePad a.transcript.task π j - latePad a.transcript.task π' j)) := fun j => by
    rw [show a.transcript.task.committee = key.committee by rw [ht]; rfl, show a.transcript.task.boxKey l' = boxKey l' key.keyNo by rw [ht]; rfl]
    exact gap _ (cut_boxKey ..) _ j
  refine ⟨first, wide, fun j => vanishing key.committee j • update (aimL w a κ h m z (δ + E) - aimR w a κ h E u) .key (boxKey l' key.keyNo) +
    Pi.single .pad (latePad a.transcript.task π j - latePad a.transcript.task π' j), ?_,
    fun j _ => by simpa only [Crowd.t, Due.crowd, Transcript.after_t, Task.after_home, fill_after, boxKey_after, due_t] using fills j⟩
  generalize hC : (w.due a κ s).crowd w.committed.length (w.of w.committed.length) v = C at crowds terms ⊢
  have ct : C.t = a.transcript.task.afterCommit := hC ▸ Transcript.after_t _
  obtain ⟨K', ta, -⟩ := Task.after_batch ht
  have cn : C.no = w.committed.length := hC ▸ rfl
  have told : C.told = κ.revealed := hC ▸ rfl
  have mem : C ∈ (w.with I v).crowds (ds ++ [w.due a κ s]) := by rw [crowds]; simp
  have ok : a.transcript.task.Ok := let ⟨_, _, _, pays⟩ := R.owes.get List.getElem?_concat_length; pays.ok
  unfold Hides
  rw [ct.trans ta]
  refine ⟨_, _, rfl, ?_, update_self .., fun τ hτ => ?_, ⟨(update_of_ne (by nofun) ..).trans (sub_zero _),
    (update_of_ne (by nofun) ..).trans (sub_zero _)⟩, fun j hj => .inr (terms j hj), fun _ h => absurd rfl h⟩
  · rw [update_self, update_of_ne (show Output.keyMask ≠ .key from nofun), box]
    exact load_zero _ _ hm
  · have ho : (κ.revealed τ).isSome := told ▸ Option.isSome_iff_ne_none.2 hτ
    have hK : τ < K.attempts := by
      have := (R.tidy.crowds.2 _ _ (crowd_at mem)).2.2.2.2 τ (told ▸ ho)
      rwa [ct, Task.after_tries, ht] at this
    have four := (batch_tries ok ht).2
    rw [sub_zero]
    exact ⟨_, hk', made w a κ h E z δ τ, cn ▸ get τ (by omega), hides_try ct ho (fun x h1 h2 _ => hC ▸ tot ok _ _ x h1 h2)
      (fun i hi => hc ▸ whole_of hG J hs R crowds (ct.trans ta) hk hi) box (quiet_of W R mem (cn.trans len.symm))⟩
end MoulinHelped.Adaptive.FirstBatch
