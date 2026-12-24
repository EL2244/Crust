import Refine.Glaze.Proof.Game.EarlyReveal
/-! # Commit follows the game -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical
open Common (Bytes Fq q Prog Two Out Dig Pad Pair call sample each)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal cells)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting

open Function
variable {G : Game} [Kit G] {O : Outside} {Γ : Setting} {κ : Key} {ρ : Ranges} {T : Table G} {i : Party G.ρ}

theorem flat_pairOf (y : List R) : Flat y (pairOf y) := ⟨fun _ => rfl, fun _ => rfl⟩
theorem padList_add (x y : Pad 10) : List.zipWith (fun c r => (c + r) % 2 ^ 10) (padList x) (padList y) = padList (x + y) := by
  refine eq_padList (by rw [List.length_zipWith, padList_length, padList_length, min_self]) fun t => ?_
  have a := padList_get x t
  have b := padList_get y t
  have la := padList_length x
  have lb := padList_length y
  generalize padList x = u at a la
  generalize padList y = v at b lb
  have ht := t.isLt
  rw [getElem!_pos _ _ (by omega)] at a b
  rw [getElem!_pos _ _ (by rw [List.length_zipWith]; omega), List.getElem_zipWith, a, b, Pi.add_apply, ZMod.val_add]

theorem commit_next (_hs : Shaped O Γ ρ) (hT : ∀ z, Reads O z (T z)) {σ σ' : Signer} {s y} (hg : Good O Γ κ ρ σ)
    (hm : Mirrors O Γ κ i σ s) {m seed} (e : σ.step O Γ κ (.commit m seed) = some (y, σ')) :
    Next O Γ κ T i σ (.commit m seed) y σ' s := by
  rcases onPool_cases e with ⟨rfl, -, rfl⟩ | ⟨p, p', hp, e1, rfl⟩
  · exact .stay hm rfl
  rcases keep_cases e1 with ⟨⟨_, rfl⟩, rfl⟩ | ⟨out, rfl, e2⟩
  all_goals clear e e1
  · exact .stay hm hp.symm
  obtain ⟨b, t, drawn, j, h1, hb, h3, ht, h4, rfl, rfl⟩ := commit_ok e2
  obtain ⟨K, hm⟩ := hm
  obtain ⟨id, h, r, H⟩ := hm p hp
  have g := hg p hp
  have hK : Γ.perBlock = G.ρ.K := K.sizes.2.2.2.2.1
  have hC : Γ.cells = 6 * 256 := by rw [Setting.cells, K.sizes.1]
  have hB : Γ.bits = 10 := K.sizes.2.2.1
  obtain ⟨n, pl⟩ := H.place K g
  have nb (b : ℕ) (k : Fin G.ρ.K) : Glaze.Game.number b k = b * Γ.perBlock + k := congrArg (b * · + k.val) hK.symm
  obtain ⟨d, hd, -⟩ := H.tagged ht
  obtain ⟨-, each⟩ := History.drawFold_each (show History.drawFold O Γ κ p t _ b Γ.perBlock = some (drawn, j) from h4)
  have bi : blockIn m = b := by
    have sh := Parse.all_ok.1 h1
    simp only [Parse.bind_some, Parse.pure_some, Prod.mk.injEq] at sh
    obtain ⟨_, _, a1, _, _, a2, ⟨-, rfl⟩, -⟩ := sh
    obtain ⟨-, -, rfl⟩ := Parse.take_some.1 a1
    exact (Parse.num_some.1 a2).2.1
  have lk := H.link
  rw [History.ready_of g (by simp [ht])] at lk
  have seedE := (lk.2 t ht).1.1
  generalize ef : stream O.H "glaze/commit" [seed, p.id, two κ.id, two b] = f at each
  have sf : streamOf O κ (str id) (.commit m seed) = some f := by rw [← ef, streamOf, bi, H.named.1]
  obtain ⟨sd, hsd⟩ := exists_str (n := 32) (Honest.read_length f 0 32)
  have st := H.stages b hb
  rw [h3] at st
  cases hst : h.stage b <;> rw [hst] at st <;> try exact st.elim
  let cm : Dig := T (.inr (.inl (.padCommit id i b sd)))
  have ecm : str cm = padCommit O.H p.id κ.id b (read f 0 32) := by
    rw [← H.named.1, K.key.1, ← hsd]; exact hT (.inr (.inl (.padCommit id i b sd)))
  let D (k : Fin G.ρ.K) := drawnOf (G := G) drawn[k.val]!
  let x : Glaze.Game.Block G (Pad 10) := fun k =>
    cells (Common.image s.1.1.1.2 (D k).2) + T (.inr (.inl (.cellPad id i b sd k)))
  let v : Vault G := { s.1.2.2 with seed := update s.1.2.2.seed (id, b) sd }
  let u : Draws.Store (Γ := G) Kit.D := { s.3 with
    drawn := fun z => if c : ∃ k : Fin G.ρ.K, z = (id, Glaze.Game.number b k) then some (D c.choose) else s.3.drawn z }
  refine ⟨⟨(s.1.1, s.1.2.1.staged id h b (.committed cm), v), s.2, u⟩, ?_, K.keep rfl rfl rfl, ?_⟩
  · unfold Follows
    rw [if_neg (by simp)]
    refine ⟨id, h.set, .commit id b, 0, .inner (.commit cm x), s, ?_, nofun, ?_, rfl, ?_, ?_,
      rfl, fun id' a => .inl (staged_pools H.named.2.1 a), by simp⟩
    · show m = _
      rw [commit_request h1, H.named.1]
    · intro q hq
      obtain rfl : p = q := Option.some.inj (hp.symm.trans hq)
      exact .inr ⟨H.named.1, H.set.1⟩
    · rw [sf]
      let : Source := ⟨fun p b => ∃ g ∈ some f, Read O G g p b⟩
      refine plain_of (x' := .inr (.commit id b)) rfl (inner_of ?_)
      simp only [Glaze.Game.control, H.named.2.1]
      rw [if_pos ⟨by simp [hd], H.set.2.2.1 ▸ hb, hst⟩]
      refine .serve_bind (cm, x) (v, u) (.serve_call ?_) (.serve_pure rfl)
      refine .bind sd (.sample _ ⟨f, rfl, .bytes 0 sd hsd⟩) (.bind cm (.call (adapted_ora _)) (.bind (fun k => (some (D k), x k)) (.each _ fun k => ?_) (.of_eq rfl)))
      obtain ⟨-, fx, a, ha, ba⟩ := st k (k.isLt.trans_eq hK.symm)
      have hS := H.set.1.trans g.set.1
      obtain rfl := K.half hS ba
      rw [← nb] at ha fx
      obtain ⟨i₀, _, at'⟩ := each k (k.isLt.trans_eq hK.symm)
      obtain ⟨rot, er, _, e1, e2⟩ := History.attempt_inv at'
      rw [← nb] at er e1
      have tw := hT (.inr (.inr (.tossOut r.seed i (Glaze.Game.number b k))))
      simp only [Reads, seedE, ← K.key.1] at tw
      have law := (K.lawful _ hS).2.2.1 _ rot _ fx (tw.2.1 rot er)
      rw [tw.1] at law
      refine .bind (some fun _ => T (.inr (.inr (.tossOut r.seed i (Glaze.Game.number b k))))) (.call ?_) ?_
      · show May _ (adapt _ _ _ _ _) _
        simp only [adapt, Ask.pool, H.named.2.2]
        exact .map _ (.call rfl) rfl
      · simp only [ha]
        exact .bind (D k) (.sample _ ⟨f, rfl, .drawn (by rw [attempting, e1, Option.bind_some, e2]; rfl) law⟩) (.bind _ (.call (adapted_ora _)) (.pure _))
    · show _ = _
      rw [ecm, padded_eq, ← (Honest.pack_flatMap 10 G.ρ.K (rowOf x) (rowOf_ok x)).1, ← hK, hB, hC]
      refine congrArg _ (List.flatMap_congr fun k hk => congrArg _ ?_)
      have hk := List.mem_range.1 hk
      obtain ⟨_, _, a⟩ := each k hk
      obtain ⟨_, -, _, -, a⟩ := History.attempt_inv a
      have c : _ = padList (cells (Common.image s.1.1.1.2 (D ⟨k, hK ▸ hk⟩).2)) := K.cells _ _ _ _ a _ (flat_pairOf _)
      have z : padList (T (.inr (.inl (.cellPad id i b sd ⟨k, hK ▸ hk⟩)))) = cellPad O.H (str id) i b (str sd) k 1536 10 :=
        hT (.inr (.inl (.cellPad id i b sd ⟨k, hK ▸ hk⟩)))
      rw [rowOf, dif_pos (hK ▸ hk), ← padList_add, ← c, z, H.named.1, hsd, K.key.1]
  · rintro _ ⟨rfl⟩
    refine ⟨id, _, r, H.put g hb (by rw [h3]) (update_self ..) rfl (fun b' c => update_of_ne (by simpa using c) ..)
      (fun b' c k hk => dif_neg ?_) ⟨st, ecm, by rw [← hsd]; exact congrArg _ (update_self ..), fun k hk => ?_⟩⟩
    · rintro ⟨k', a⟩
      exact number_ne c.symm (hK ▸ hk) (hK ▸ (Prod.mk.inj a).2)
    · have c : ∃ k' : Fin G.ρ.K, (id, b * Γ.perBlock + k) = (id, Glaze.Game.number b k') := ⟨⟨k, hK ▸ hk⟩, by rw [nb]⟩
      have a : c.choose.val = k := by
        have := (Prod.mk.inj c.choose_spec).2
        rw [nb] at this
        omega
      obtain ⟨_, _, at'⟩ := each k hk
      obtain ⟨_, -, _, e1, -⟩ := History.attempt_inv at'
      exact ⟨(dif_pos c).trans (by simp only [D, a]), _, _, _, _, _, _, e1⟩

end Refine.Glaze.Play
