import Refine.Glaze.Proof.Game.Dry
import Refine.Glaze.Proof.Game.Places
/-! # Prove follows the game -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical
open Common (Bytes Fq q Prog Two Out Dig Pad Pair call sample each)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal cells)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting

namespace Late
variable {G : Game} [Kit G] {O : Outside} {Γ : Setting} {κ : Key} {ρ : Ranges} {T : Table G} {i : Party G.ρ}
attribute [local instance] dry

/-- The twist of party l for attempt n. -/
def twist (T : Table G) (seed : Dig) (l : Party G.ρ) (n : ℕ) : Twist G.R := T (.inr (.inr (.tossOut seed l n)))
theorem still_prove {sent} {s : St G} {id r n ct c o} (hr : s.2 id = some r) (ok : Bool)
    (hb : Board O Γ i (.prove (id, i, r.own.1) ⟨n, ct, c, twist T r.seed i n, r.lam, o, (r.coins n).link r.lam⟩
      ((s.3.drawn (id, n)).elim 0 (·.1.1))) ok) : Still O Γ T i sent s (.prove id n ct c o) ok := by
  refine .map ok (.call ?_) rfl
  simp only [adapt, Glaze.Game.Ask.pool, hr]
  exact .bind _ (.call rfl) (.map ok (.call hb) rfl)
theorem moves_prove {s : St G} {f id b k os y l r} (hr : s.2 id = some r)
    (m : May (Still O Γ T i (fun _ => none) s) (control s.1.1 i 0 (.inr (.prove id b k os)) s.1.2.1) (y, l)) :
    Moves O Γ T i f 0 (.inr (.prove id b k os)) s (if y = .refused then .inner .refused else .proved y ((r.coins (number b k)).link r.lam))
      ⟨(s.1.1, l, s.1.2.2), s.2, s.3⟩ :=
  .dry (step_of (.map _ (.call (a := Under O Γ T i 0 s.3) (x := .inr _) (inner_still m)) (by simp only [hr]; rfl)))
theorem staged_pools {l : Ledger G} {id h b st} (hl : l.pools id = some h) (id') (c : (l.staged id h b st).pools id' ≠ none) :
    l.pools id' ≠ none := by
  by_cases e : id' = id
  · simp [e, hl]
  · simpa [Ledger.staged, Function.update_of_ne e] using c
theorem staged_stage {l : Ledger G} {id h b st h'} (e : h' ∈ (l.staged id h b st).pools id) : h'.stage b = st := by
  simp only [Ledger.staged, Function.update_self, Option.mem_def, Option.some.injEq] at e
  rw [← e]; exact Function.update_self ..
theorem chal_list (c : Chal) : (chal c).toList = List.ofFn c := Vector.toList_ofFn
/-- The place of the party, and the size of the set. -/
theorem holds_place {p : Pool} {s : St G} {id h r} (H : Holds O Γ κ i p s id h r) (K : Keyed O Γ κ i s) (g : PoolGood O Γ κ ρ p) :
    p.set.length = h.set.card ∧ i ∈ h.set ∧ placeOf h.set i = p.place := by
  have e : p.set.length = h.set.card := by rw [← H.set.1, across_length]
  exact ⟨e, placeOf_eq (e ▸ g.place.1) (by rw [H.set.1, g.place.2, K.key.1])⟩
theorem inWindow (K : Γ.level = G.ρ.start ∧ Γ.window = Row.window) (S : Finset (Party G.ρ)) (os : Party G.ρ → Score) :
    InWindow Γ (across S fun j => field (os j)) ↔ G.ρ.InWindow (∑ j ∈ S, os j) := by
  rw [InWindow, across_sum, ← map_sum, field_val, K.1, K.2]; rfl
theorem ofFn_at {α : Type} [Inhabited α] {n} (f : Fin n → α) (k : Fin n) : (List.ofFn f)[k.val]! = f k := by simp
theorem link_eq (x : Glaze.Game.Coin) (lam) : four (x.link lam) = (coin x).link (four lam) := by
  funext j; simp [four, coin, Coin.link, Glaze.Game.Coin.link]

theorem prove_next (hT : ∀ z, Reads O z (T z)) {σ σ' : Signer} {s y} (hg : Good O Γ κ ρ σ)
    (hm : Mirrors O Γ κ i σ s) {m seed} (e : σ.step O Γ κ (.prove m seed) = some (y, σ')) : Next O Γ κ T i σ (.prove m seed) y σ' s := by
  rcases onPool_cases e with ⟨rfl, -, rfl⟩ | ⟨p, p', hp, e', rfl⟩
  · exact .stay hm rfl
  clear e
  rcases prove_cases e' with ⟨⟨_, rfl⟩, rfl⟩ | ⟨b, k, sent, drawn, bd, c, rest⟩
  · exact .stay hm hp.symm
  obtain ⟨id, h, r, H⟩ := hm.2 p hp
  have g := hg p hp
  have K := hm.1
  obtain ⟨c1, c2, hb, hk, c3, c4⟩ := called_ok c
  have hbl := (History.called_inv c).1
  obtain ⟨card, mem, place⟩ := holds_place H K g
  have st := H.stages b hb
  rw [c3] at st
  obtain ⟨ct, picks, o, hst, kept, drew, hct, pk, sc⟩ : ∃ ct picks o, h.stage b = .scored ct picks o ∧ Kept O Γ p id r s.3 κ b ∧
      (∀ k < Γ.perBlock, Drew O id s.3 (b * Γ.perBlock + k) drawn[k]!) ∧ str ct = bd.content ∧ Picked bd picks o := by
    revert st; cases h.stage b <;> simp only [Staged, false_imp_iff, and_imp]
    · exact fun _ _ a => (c4 a).elim
    · exact fun a b _ d f => ⟨_, _, _, rfl, a, b, d, f⟩
  have pb := K.sizes.2.2.2.2.1
  let kk : Fin G.ρ.K := ⟨k, pb ▸ hk⟩
  let os : Party G.ρ → Score := fun j => field.symm sent[placeOf h.set j]!
  have hsent : across h.set (fun j => field (os j)) = sent := by
    simp only [os, RingEquiv.apply_symm_apply]; exact across_get (c2.trans card)
  have carry : Carries i id h.set (.prove id b kk os) (.prove m seed) := by
    show m = _; rw [hsent, H.named.1]; exact prove_request c1
  have num : number b kk = b * Γ.perBlock + k := by rw [pb]; rfl
  have changed : ∀ x : Block, x ≠ .bound drawn bd → ¬ (some ((p.put b x).wipe Γ b) = σ.pool) := fun x hx c => by
    rw [hp] at c
    have : ((p.put b x).wipe Γ b).state[b]! = x := History.put_same p (g.each.2.2 ▸ hb)
    rw [Option.some.inj c, c3] at this; exact hx this.symm
  rcases rest with ⟨⟨err, rfl⟩, rfl⟩ | ⟨out, links, rfl, ol, rfl⟩
  · have mv : May (Still O Γ T i (fun _ => none) s) (control s.1.1 i 0 (.inr (.prove id b kk os)) s.1.2.1)
        (.refused, s.1.2.1.staged id h b .used) := by
      simp only [Glaze.Game.control, H.named.2.1, hst]
      split
      · split
        · exact .bind false (.call (still_prove H.named.2.2 false nofun)) (.pure _)
        · exact .pure _
      · exact .pure _
    refine ⟨⟨(s.1.1, s.1.2.1.staged id h b .used, s.1.2.2), s.2, s.3⟩, ?_, K.keep rfl rfl rfl,
      fun _ q => ⟨id, _, r, Option.some.inj q ▸ H.spent g hb (x := .used) nofun _ (.inl rfl)
      (l := s.1.2.1.staged id h b .used) (Function.update_self ..) ⟨rfl, rfl, rfl⟩ (fun _ n => Function.update_of_ne n ..) trivial⟩⟩
    unfold Follows
    rw [if_neg (by simpa using changed .used nofun)]
    refine ⟨id, h.set, _, 0, _, s, carry, nofun, fun _ q => .inr (Option.some.inj (hp.symm.trans q) ▸ ⟨H.named.1, H.set.1⟩), rfl,
      moves_prove H.named.2.2 mv, by simp [Shows], rfl, fun id' c => .inl (staged_pools H.named.2.1 id' c), fun m' hm' h' hh => ?_⟩
    obtain ⟨⟨⟩⟩ | ⟨-, _, ⟨⟩⟩ := hm'
    rw [← hbl]; exact staged_stage hh
  · have og := ol
    unfold Pool.openLeaf at ol
    simp only [run_bind, run_pure, run_except, run_option, run_call, need_ok, orElse_ok, Prod.mk.injEq] at ol
    obtain ⟨pick, p1, -, ⟨p2, p3⟩, t, p4, values, -, stm, p5, π, p6, rfl, rfl⟩ := ol
    have lk := H.link
    rw [History.ready_of g (by simp [p4])] at lk
    obtain ⟨⟨seedE, lamE⟩, -⟩ := lk.2 t p4
    have so : bd.scores[k]! = field (o kk) := by rw [sc]; exact ofFn_at (fun k => field (o k)) kk
    obtain ⟨cc, hc, ce⟩ : ∃ cc, picks kk = some cc ∧ pick.c = chal cc := by
      have len : bd.picks.length = G.ρ.K := by simpa using congrArg List.length pk
      have := congrArg (·[k]!) pk
      rw [getElem!_pos _ k (by rw [List.length_map, len]; exact kk.isLt), List.getElem_map, ← getElem!_pos bd.picks k (len ▸ kk.isLt), p1,
        show (List.ofFn _)[k]! = _ from ofFn_at (fun k => (picks k).map chal) kk] at this
      obtain ⟨cc, a, b⟩ := Option.map_eq_some_iff.1 this.symm
      exact ⟨cc, a, b.symm⟩
    obtain ⟨co, -, x, hx, bx⟩ := kept k hk
    obtain ⟨hd, -⟩ := drew k hk
    have lnk : four ((r.coins (b * Γ.perBlock + k)).link r.lam) = p.coins[b * Γ.perBlock + k]!.link t.lambda := by
      rw [link_eq, co, lamE]
    have own : os i = o kk := by
      show field.symm _ = _; rw [place, p2, so, RingEquiv.symm_apply_apply]
    have div : (b * Γ.perBlock + k) / Γ.perBlock = b := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hk, Nat.zero_add]
    have mv : May (Still O Γ T i (fun _ => none) s) (control s.1.1 i 0 (.inr (.prove id b kk os)) s.1.2.1)
        (.proved ct kk (o kk), s.1.2.1.staged id h b (.proved ct kk cc os)) := by
      simp only [Glaze.Game.control, H.named.2.1, hst, hc]
      rw [if_pos ⟨own, (inWindow K.window _ _).1 (hsent ▸ p3)⟩]
      refine .bind true (.call (still_prove H.named.2.2 true fun _ => ?_)) (.pure _)
      obtain ⟨seeds, b1, b2⟩ := H.binds
      rw [num]
      refine ⟨_, _, seeds, b1, _, by rw [show s.3.listed _ = _ from hx]; rfl, p.digests[b]!, values, seed, π, ?_⟩
      dsimp only
      rw [div, b2 b hb (by rw [c3]), bx, hd, ← p6]
      obtain ⟨rot, hrot, rfl⟩ : ∃ rot, (O.expand t.seed κ.id (b * Γ.perBlock + k) >>= O.rounded) = some rot ∧ _ = stm := by
        unfold Pool.statement at p5
        obtain ⟨rot, a, b⟩ := Option.bind_eq_some_iff.1 p5
        exact ⟨rot, a, Option.some.inj b⟩
      have tw := hT (.inr (.inr (.tossOut r.seed i (b * Γ.perBlock + k))))
      simp only [Reads, seedE, ← K.key.1] at tw
      congr 1
      simp only [statement, div, lnk, lamE, hct, so, H.named.1, ← K.key.1, ce, chal_list, twist, tw.2.2 rot hrot, ← tw.1]
    refine ⟨⟨(s.1.1, s.1.2.1.staged id h b (.proved ct kk cc os), s.1.2.2), s.2, s.3⟩, ?_, K.keep rfl rfl rfl,
      fun _ q => ⟨id, _, r, Option.some.inj q ▸ H.spent g hb (x := .proved _ _ bd k sent) nofun _ (.inl rfl)
      (l := s.1.2.1.staged id h b (.proved ct kk cc os)) (Function.update_self ..) ⟨rfl, rfl, rfl⟩ (fun _ n => Function.update_of_ne n ..) ?_⟩⟩
    · unfold Follows
      rw [if_neg (by simp)]
      refine ⟨id, h.set, _, 0, _, s, carry, nofun, fun _ q => .inr (Option.some.inj (hp.symm.trans q) ▸ ⟨H.named.1, H.set.1⟩), rfl,
        moves_prove H.named.2.2 mv, ?_, rfl, fun id' c => .inl (staged_pools H.named.2.1 id' c), fun m' hm' => by simp at hm'⟩
      rw [if_neg nofun, num]
      show List.IsPrefix _ _
      rw [lnk, hct, ← so, Pool.head, if_pos K.plain]
      simp only [List.append_assoc]
      rw [← List.append_assoc (Pool.view ..)]
      exact List.prefix_append _ _
    · show Staged O Γ p id r s.1.2.2 s.3 κ b _ (Function.update h.stage b _ b)
      rw [Function.update_self]
      exact ⟨rfl, hct, ⟨pick, p1, ce⟩, by rw [H.set.2.1, hsent], lnk.symm, _, hd, fun _ => rfl, fun _ => rfl⟩
end Late
end Refine.Glaze.Play
