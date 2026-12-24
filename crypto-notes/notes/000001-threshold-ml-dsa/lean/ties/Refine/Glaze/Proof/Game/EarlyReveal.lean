import Refine.Glaze.Proof.Game.EarlyBase
import Refine.Glaze.Proof.Game.Dry
/-! # Reveal follows the game -/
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

/-- The own place of a member. -/
theorem Holds.place {p s id h r} (H : Holds O Γ κ i p s id h r) (K : Keyed O Γ κ i s) (g : PoolGood O Γ κ ρ p) :
    p.set.length = h.set.card ∧ At h.set p.place i := by
  have n : p.set.length = h.set.card := by rw [← H.set.1, across_length]
  exact ⟨n, at_of_val (n ▸ g.place.1) (by rw [H.set.1, g.place.2, K.key.1])⟩
theorem Holds.tagged {p s id h r t} (H : Holds O Γ κ i p s id h r) (ht : p.toss = some t) : ∃ d, h.tag = some d ∧ str d = t.seed := by
  have := H.tag
  rw [ht] at this
  exact Option.map_eq_some_iff.1 this

theorem reveal_next (_hs : Shaped O Γ ρ) (hT : ∀ z, Reads O z (T z)) {σ σ' : Signer} {s y} (hg : Good O Γ κ ρ σ)
    (hm : Mirrors O Γ κ i σ s) {m M} (e : σ.step O Γ κ (.reveal m M) = some (y, σ')) : Next O Γ κ T i σ (.reveal m M) y σ' s := by
  rcases onPool_cases e with ⟨rfl, -, rfl⟩ | ⟨p, p', hp, e1, rfl⟩
  · exact .stay hm rfl
  rcases keep_cases e1 with ⟨⟨_, rfl⟩, rfl⟩ | ⟨out, rfl, e2⟩
  all_goals clear e e1
  · exact .stay hm hp.symm
  obtain ⟨b, cms, sums, t, drawn, cm, h1, h2, -, hb, ht, h3, h4, rfl⟩ := reveal_ok (run_except.1 e2)
  obtain ⟨K, hm⟩ := hm
  obtain ⟨id, h, r, H⟩ := hm p hp
  have g := hg p hp
  obtain ⟨n, pl⟩ := H.place K g
  obtain ⟨d, hd, ed⟩ := H.tagged ht
  have req := reveal_request h1
  have sh := Parse.all_ok.1 h1
  simp only [Parse.bind_some, Parse.pure_some, Prod.mk.injEq] at sh
  obtain ⟨_, _, -, _, _, -, _, _, -, _, _, a4, _, _, a5, ⟨-, -, -, rfl, rfl⟩, -⟩ := sh
  obtain ⟨c, hc⟩ := exists_strs (S := h.set) (h2.trans n) (Parse.many_shape a4).2.1
  obtain ⟨w, hw⟩ := exists_padded (G := G) (b := _) ((Parse.take_le a5).1.trans (by
    rw [Setting.cells, K.sizes.1, K.sizes.2.2.1, K.sizes.2.2.2.2.1]))
  have st := H.stages b hb
  rw [h3] at st
  cases hst : h.stage b <;> rw [hst] at st <;> try exact st.elim
  rename_i cm'
  obtain ⟨k1, k2, k3, k4⟩ := st
  have own : c i = cm' := str_inj.1 (by rw [k2, ← h4, hc, pl.get])
  let l₀ : Ledger G := { s.1.2.1 with approved := update s.1.2.1.approved 0 (some ([0, 0] ++ M)) }
  let mu := read (O.shake (read (O.shake s.1.1.pk.encode) 0 64 ++ ([0, 0] ++ M))) 0 64
  let z : Ora G := .content id (h.tag.getD 0) b mu (fun j => if j ∈ h.set then some (c j) else none) w
  let v : View G := ⟨[0, 0] ++ M, c, w⟩
  have emu : mu = read (O.shake (Γ.tr ++ [0, 0] ++ M)) 0 64 := by rw [K.pk.2, K.pk.1, List.append_assoc]
  refine ⟨⟨(s.1.1, l₀.staged id h b (.bound v (T (.inr (.inl z)))), s.1.2.2), s.2, s.3⟩, ?_, K.keep rfl rfl rfl, ?_⟩
  · unfold Follows
    rw [if_neg (by simp)]
    refine ⟨id, h.set, .reveal id b c w, 0, .inner (.seed (s.1.2.2.seed (id, b))), ⟨(s.1.1, l₀, s.1.2.2), s.2, s.3⟩, ?_, nofun, ?_, ?_, ?_, k3.symm,
      rfl, fun id' a => .inl (staged_pools (l := l₀) H.named.2.1 a), by simp⟩
    · show m = _
      rw [req, H.named.1, ← hc, hw]
    · intro q hq
      obtain rfl : p = q := Option.some.inj (hp.symm.trans hq)
      exact .inr ⟨H.named.1, H.set.1⟩
    · let := dry
      refine .dry (plain_of (x' := .inl _) rfl (inner_of ?_))
      exact .serve_pure (by rw [if_pos rfl])
    · let := dry
      refine .dry (plain_of (x' := .inr (.reveal id b c w)) rfl (inner_of (s := ⟨(s.1.1, l₀, s.1.2.2), s.2, s.3⟩) ?_))
      have a1 : l₀.pools id = some h := H.named.2.1
      have a2 : l₀.approved 0 = some ([0, 0] ++ M) := by simp [l₀]
      simp only [Glaze.Game.control, a1, a2, hst, own, if_true]
      refine .serve_bind mu _ (.serve_const _ (digest_may hT (fun y => .call (op_hash _ _ y)) _ _)) ?_
      refine .serve_bind _ _ (.serve_call (op_ora _ _ z)) ?_
      exact .serve_bind _ _ (.serve_call (.map _ (.pure _) rfl)) (.serve_pure rfl)
  · rintro _ ⟨rfl⟩
    refine ⟨id, _, r, H.put g hb (by rw [h3]) (update_self ..) rfl (fun _ _ => rfl) (fun _ _ _ _ => rfl)
      ⟨k1, k4, rfl, ?_, congrArg (fun x => read (O.shake x) 0 64) (List.append_assoc ..), by rw [H.set.2.1]; exact hc, hw.symm⟩⟩
    have := hT (.inr (.inl z))
    have ed : str (h.tag.getD 0) = t.seed := by rw [hd]; exact ed
    simp only [Reads, z] at this
    rw [this, show given (fun j => if j ∈ h.set then some (c j) else none) = _ from given_onSet c, across_map, across_map,
      H.named.1, ed, emu, hw, ← H.set.1, across_map, ← hc]

end Refine.Glaze.Play
