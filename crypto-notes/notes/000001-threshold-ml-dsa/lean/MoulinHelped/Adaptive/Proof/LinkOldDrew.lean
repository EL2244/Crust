import MoulinHelped.Adaptive.Proof.LinkOldWins
/-! # Lemmas of the static proof, for the relation with real tags -/
noncomputable section
variable [MoulinHelped.Adaptive.Bad] [MoulinHelped.Adaptive.Link.Side]
namespace MoulinHelped.Adaptive.Link
open MoulinHelped.Adaptive.FirstBatch
open Moulin Moulin.Proof.Box MoulinMajority
open Classical Function Finset Shared.Games Moulin.Proof Common MoulinHelped.Adaptive.Fast.First
open Moulin.Engine (nth)
open Moulin.Proof.Up.Gate (boxTry addBlocks lookup_of_mem)
variable {G : Setup} {g : Oracles} {w₀ w : World G} {s : State G} {ds : List (Due G)} {p : Passed' G} {γ : Gap G} {l : List KeyState}
  {a : PrepRun G} {κ : PrepResult G} {I : SessionId G} {S : Finset (Party G)} {key : KeyInfo} {K : Size} {h : Party G} {k : KeyState} {E : Fin 32 → Pair}
variable {u : Fin 3 → Fin 5912 → Twin} {π π' : Table G} {wd : Fin 1301 → ℤ} {z : Fin 8 → FirstBatch.Drawn} {δ : Fin 32 → Pair} {m : Fin 2816 → Fp}
  {v : Party G → OutputShares} {C : Crowd G} {aim : OutputShares}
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
end
variable (w a κ) in
/-- What the simulator's side holds at the first commit of a batch, for the secrets aim and the streams π. -/
def adding (key : KeyInfo) (aim : OutputShares) (π : Table G) (j : Party G) : OutputShares :=
  vanishing key.committee j • (aim - w.secrets a κ) + Pi.single .pad (latePad a.transcript.task π j)
theorem fill_adding {aim' : OutputShares} (ht : a.transcript.task = .batch S key K) (y : Vals) (l : List KeyState) (raw : OutputShares) (j : Party G) :
    fill a.transcript.task j (y - vanishing key.committee j • fullKey l key.keyNo) (raw + adding w a κ key aim' π' j) =
      fill a.transcript.task j y (raw + (w.added a κ aim π + midOwn a.transcript.task wd) j) -
        (vanishing key.committee j • update (aim - aim') .key (boxKey l key.keyNo) +
          Pi.single .pad (latePad a.transcript.task π j - latePad a.transcript.task π' j)) := by
  funext x
  rw [fill_batch ht, fill_batch ht, own_zero ht, add_zero]
  by_cases hx : x = .key
  · subst hx
    simp only [update_self, Pi.smul_apply, Pi.sub_apply, Pi.add_apply, Pi.single_eq_of_ne (show Output.key ≠ .pad from nofun), add_zero]
    rw [← cutL_apply, map_sub, map_smul, cutL_apply, cutL_apply, cut_fullKey]
  · simp only [update_of_ne hx, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, added_batch ht, adding, adds ht, smul_sub, Pi.single_sub]
    abel
theorem drew {aim' : OutputShares} (hG : G.Ok) (W : Well w₀ g s ds) (J : Joined g w₀ s ds p γ l) (hs : ¬ s.Torn) (hp : w.committed = w₀.committed)
    (ht : a.transcript.task = .batch S key K) (hk : l[key.keyNo]? = some k) (hc : k.cls.row = a.transcript.task.row) (hn : K.attempts / 4 ≤ 8)
    (hm : m = low u + fun i : Fin 2816 => flat (modP k.s) i)
    (same : ∀ x, (∀ τ, x = .nonce τ → (κ.revealed τ).isSome) → aim' x = aimR w a κ h E u x)
    (R : Well (w.with I (w.added a κ (aimL w a κ h m z (δ + E)) π + midOwn a.transcript.task wd)) g s (ds ++ [w.due a κ s]))
    (terms : let C := (w.due a κ s).crowd w.committed.length (w.of w.committed.length) (w.added a κ (aimL w a κ h m z (δ + E)) π + midOwn a.transcript.task wd)
      ∀ j ∈ C.t.parties \ G.corrupt, depositShare C.t j (C.pool g key) (C.E j - (vanishing key.committee j •
        update (aimL w a κ h m z (δ + E) - aim') .key (boxKey l key.keyNo) +
          Pi.single .pad (latePad a.transcript.task π j - latePad a.transcript.task π' j))) = depositShare C.t j (C.pool g key) (C.E j)) :
    Drew g w s a κ l (l.set key.keyNo (addBlocks k (FirstBatch.blocks w a κ h E w.committed.length (K.attempts / 4) hn z δ)))
      (w.added a κ (aimL w a κ h m z (δ + E)) π + midOwn a.transcript.task wd) (adding w a κ key aim' π') := by
  have lt := (List.getElem?_eq_some_iff.1 hk).1
  have len : ds.length = w.committed.length := hp ▸ W.owes.length
  have crowds := (crowds_with (I := I) (v := w.added a κ (aimL w a κ h m z (δ + E)) π + midOwn a.transcript.task wd) (D := w.due a κ s) len).trans
    (congrArg (· ++ _) (crowds_congr hp))
  have tot := tot_of (w := w) (s := s) (κ := κ) (aim := aimL w a κ h m z (δ + E)) (π := π) (wd := wd) hG ht
  have gap := fill_adding (w := w) (κ := κ) (π := π) (π' := π') (wd := wd) (aim := aimL w a κ h m z (δ + E)) (aim' := aim') ht
  have hk' : (l.set key.keyNo (addBlocks k (FirstBatch.blocks w a κ h E w.committed.length (K.attempts / 4) hn z δ)))[key.keyNo]? = some _ :=
    List.getElem?_set_self lt
  have wide : Widens a.transcript.task w.committed.length l (l.set key.keyNo (addBlocks k (FirstBatch.blocks w a κ h E w.committed.length (K.attempts / 4) hn z δ))) := by
    generalize hb : FirstBatch.blocks w a κ h E w.committed.length (K.attempts / 4) hn z δ = bl
    rw [ht]
    refine ⟨k, hk, bl, by simpa [← hb, FirstBatch.blocks] using hn, fun b hb' => ?_, rfl⟩
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 (hb ▸ hb' : b ∈ FirstBatch.blocks w a κ h E w.committed.length (K.attempts / 4) hn z δ)
    have := j.2
    constructor <;> dsimp only <;> omega
  have get (τ) (hb : τ / 4 < K.attempts / 4) := found (w := w) (a := a) (κ := κ) (h := h) (E := E) (z := z) (δ := δ) hn hb
    (hp ▸ (J.counted _ _ hk).blocks.1)
  generalize l.set key.keyNo (addBlocks k (FirstBatch.blocks w a κ h E w.committed.length (K.attempts / 4) hn z δ)) = l' at hk' wide ⊢
  have box : boxKey l' key.keyNo = keyAndGram a.transcript.task.row k.s := by rw [boxKey, hk', ← hc]; rfl
  rw [show boxKey l key.keyNo = boxKey l' key.keyNo by rw [box, boxKey, hk, ← hc]; rfl] at terms
  have first : ∃ aim π', ∃ y : Party G → Vals, w.added a κ (aimL w a κ h m z (δ + E)) π + midOwn a.transcript.task wd =
    w.added a κ aim π' + fun j => Pi.single .wideMask (y j) := ⟨_, π, _, rfl⟩
  generalize w.added a κ (aimL w a κ h m z (δ + E)) π + midOwn a.transcript.task wd = v at R crowds tot gap first terms ⊢
  have fills : ∀ j, fill a.transcript.task j ((w.due a κ s).key j - vanishing a.transcript.task.committee j • a.transcript.task.fullKey l')
      ((w.due a κ s).raw j + adding w a κ key aim' π' j) = fill a.transcript.task j ((w.due a κ s).key j) ((w.due a κ s).raw j + v j) -
        (vanishing key.committee j • update (aimL w a κ h m z (δ + E) - aim') .key (boxKey l' key.keyNo) +
          Pi.single .pad (latePad a.transcript.task π j - latePad a.transcript.task π' j)) := fun j => by
    rw [show a.transcript.task.committee = key.committee by rw [ht]; rfl, show a.transcript.task.fullKey l' = fullKey l' key.keyNo by rw [ht]; rfl]
    exact gap _ _ _ j
  refine ⟨first, wide, fun j => vanishing key.committee j • update (aimL w a κ h m z (δ + E) - aim') .key (boxKey l' key.keyNo) +
    Pi.single .pad (latePad a.transcript.task π j - latePad a.transcript.task π' j), ?_,
    fun j _ => by simpa only [Crowd.t, Due.crowd, Transcript.after_t, Task.after_home, fill_after, boxKey_after, due_t] using fills j⟩
  generalize hC : (w.due a κ s).crowd w.committed.length (w.of w.committed.length) v = C at crowds terms ⊢
  have ct : C.t = a.transcript.task.afterCommit := hC ▸ Transcript.after_t _
  obtain ⟨K', ta, -⟩ := Task.after_batch ht
  have cn : C.no = w.committed.length := hC ▸ rfl
  have told : C.told = κ.revealed := hC ▸ rfl
  have mem : C ∈ (w.with I v).crowds (ds ++ [w.due a κ s]) := by rw [crowds]; simp
  have ok : a.transcript.task.Ok := let ⟨_, _, _, pays⟩ := R.owes.get List.getElem?_concat_length; pays.ok
  have at' {B : Vals} (x) (h1 : x ≠ .key) (hx : ∀ τ, x = .nonce τ → (κ.revealed τ).isSome) :
      update (aimL w a κ h m z (δ + E) - aim') .key B x = update (aimL w a κ h m z (δ + E) - aimR w a κ h E u) .key B x := by
    rw [update_of_ne h1, update_of_ne h1, Pi.sub_apply, Pi.sub_apply, same x hx]
  unfold Hides
  rw [ct.trans ta]
  refine ⟨_, _, rfl, ?_, update_self .., fun τ hτ => ?_, ⟨(at' .macKeys nofun nofun).trans ((update_of_ne (by nofun) ..).trans (sub_zero _)),
    (at' .part nofun nofun).trans ((update_of_ne (by nofun) ..).trans (sub_zero _))⟩, fun j hj => .inr (terms j hj), fun _ h => absurd rfl h⟩
  · rw [at' .keyMask nofun nofun, update_self, update_of_ne (show Output.keyMask ≠ .key from nofun), box]
    exact load_zero _ _ hm
  · have ho : (κ.revealed τ).isSome := told ▸ Option.isSome_iff_ne_none.2 hτ
    have hK : τ < K.attempts := by
      have := (R.tidy.crowds.2 _ _ (crowd_at mem)).2.2.2.2 τ (told ▸ ho)
      rwa [ct, Task.after_tries, ht] at this
    have four := (batch_tries ok ht).2
    rw [sub_zero]
    exact ⟨_, hk', made w a κ h E z δ τ, cn ▸ get τ (by omega), (hides_try (u := u) ct ho (fun x h1 h2 _ => hC ▸ tot ok _ _ x h1 h2)
      (fun i hi => hc ▸ whole_of hG J hs R crowds (ct.trans ta) hk hi) box (quiet_of W R mem (cn.trans len.symm))).congr
        (at' (.nonce τ) nofun fun _ e => Output.nonce.inj e ▸ ho) (at' (.cross τ) nofun nofun) (by rw [update_self, update_self])
        (at' (.noise τ) nofun nofun)⟩
end MoulinHelped.Adaptive.Link
