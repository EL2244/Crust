import SpongeEnd.Entire
import Small.KeepOn
import Sponge.FullHash
import Sponge.FullTop
import Sponge.FullMarks
import Sponge.Run
import Sponge.Real
/-! A binary that passes the checks runs over each permutation with the pair of cSHAKE256 and keeps the store. -/
namespace Small
open Threshold Threshold.Processor
open Lang Ir
open Sponge (firstBlock keccakF)
open KCode.Ora (asks asking)
attribute [local irreducible] fuel

theorem onStore_asks {c : Stmt} : ∀ {top}, onStore top c = true → onStore top (asks c) = true := by
  induction c with
  | seq a b iha ihb => intro _ h; rw [onStore, Bool.and_eq_true] at h; rw [asks, onStore, iha h.1, ihb h.2]; rfl
  | ite c a b iha ihb => intro _ h; rw [onStore, Bool.and_eq_true] at h; rw [asks, onStore, iha h.1, ihb h.2]; rfl
  | «for» i lo hi b ih => exact ih
  | call g b res x args arrs ih =>
    intro _ h
    rw [asks]
    split
    · exact (by decide +kernel : onStore false KCode.Ora.kem_sha.body = true)
    · exact ih (top := false) h
  | _ => exact id
theorem six_fit {O : Oracle} {p : Proc} (h : onStore true p.body = true) :
    ∀ {ins : List Bytes}, ins.length = 6 → Lengths (ins.getD 0 []).length (ins.getD 1 []).length (trace O p ins)
  | x :: y :: l, _ => trace_fit O h x y l
variable {D : Data} {keeps : List (Nat × EntryInfo)} {vec : Proc → Option (Fn × (Dyn → Processor.K Unit))} {S : Source} {k : Nat}
  {g : Nat → Nat → Nat → Nat → Processor.K Unit} {ε : Type} {code : ε → Proc} {bare : ε → Prop}
variable (D keeps vec S k g code bare) in
structure BuiltOn : Prop where
  lowers : Lowers (D.cfg5 vec)
  source : S.Ok
  data : D.Ok vec S
  full : D.FullOk vec S
  keyed : D.Keyed S k ∧ ∀ x ∈ keeps, D.off x.2.part ≠ k
  sha : ShaRuns D vec S k g
  entry : ∀ e, (key (code e).head.name, code e) ∈ S.E
  kept : ∀ e, D.keepOk keeps (code e) = true ∧ onStore true (code e).body = true
  ends : ∀ e, (∀ q, D.fn vec S (key (code e).head.name) = some q → ends q = true) ∨ bare e
variable (B : BuiltOn D keeps vec S k g code bare)
include B
theorem BuiltOn.store (e) : onStore true (asking (code e)).body = true := by
  rw [asking_entry B.source B.full (B.entry e)]; exact onStore_asks (B.kept e).2
theorem BuiltOn.place {i} (hi : D.tbl kf = some i) : i.at_ = k ∧ 16 ≤ i.room ∧ 1 ≤ i.cost ∧ k < D.image.bytes.length := by
  obtain ⟨i', a, b⟩ := B.keyed.1.perm.place
  rw [hi] at a; cases a; exact b
/-- An entire call on a machine that carries out π at k. -/
theorem BuiltOn.driven {π : Sponge.St → Sponge.St} (hπ : π firstBlock = keccakF firstBlock) (e P ins junk s) {c0 : Call}
    (hc0 : (D.keeping keeps code).call code e P ins (fun _ => true) junk true = c0) (hR : c0.Ready s ins) (z : bare e → ins.take 2 = [[], []])
    {t} (ht : trace (Sponge.Five.sponge π) (asking (code e)) ins = t) (hn : Ev.fault ∉ t) (hf : Few t) {N R φ} (d : Drives π c0 k D.tbl s.mem N R φ) :
    ∃ u, ((D.held5 keeps vec S k g (code e) P c0.lens).feed t).1 = u ++ [.leak c0.swept] ∧ noLeak u = noLeak t ∧
      let y := final (ins.getD 0 [], ins.getD 1 []) u; R fuel s = φ (unhash u ++ [.leak (c0.swept ++ y.1 ++ y.2)]) := by
  subst ht
  let c := c0.hooked (D.image.hooks ++ [(k, .cshake, 0)]) true
  have hc : OfKeepOn D keeps k (code e) c := by subst hc0; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hR' : c.Ready s ins := hR.hooked _ _
  have cv : Covers { c with I := D.imageAt k, ideal := true } N := by subst hc0; exact d.covers
  have pm : ∀ F i, D.tbl kf = some i → Permuting π c N F s.mem i := fun F i hi E dep io a fp s t b s' u v =>
    (d.perm _ i hi E dep io a fp s t b s' u v).hooked _ _
  obtain ⟨n, u, m, h0, h1, h2, h3, h4, h5⟩ := entire_on (g := g) (N := lump5 N) B.lowers B.source B.data B.full B.keyed.1.perm B.keyed.2
    (B.entry e) (B.kept e).1 hc hR' (Sponge.Five.sponge π) hn (B.store e) ((B.ends e).imp_right z)
    (fun s pc l s' a b h z => .inl (d.covers s pc l s' a b (fun _ => by
      have := h rfl
      simp only [c, Call.hooked, List.lookup_append, Option.or_eq_none_iff] at this
      exact this.2) z))
    ⟨fun s j l s' a b z w => .inl (d.out s j l s' a b z w), fun _ _ _ _ _ _ w => by rw [hc.durable] at w; cases w⟩
    (fun f a y n i hk hi vs fp s r hr => hook_runs5 B.source B.data B.keyed.1 hR' hc.T hc.I rfl _ cv (pm _) d.plain hπ hk hi _ vs fp s r hr)
    (B.sha π c s ins N _ hR' hc.T hc.I cv (pm _) fun n s u s' z w => (z.noHash d.plain).words w)
  obtain ⟨j, hj⟩ : ∃ j, fuel = n + (j + 1) := ⟨fuel - n - 1, by omega⟩
  refine ⟨u, by subst hc0; exact h4, h5, ?_⟩
  rw [hj]
  exact d.lumped5 h1 (fun l n w => hf l n (hash_feed _ (h4 ▸ List.mem_append_left _ w))) (d.last m _ j h2 h3)
theorem BuiltOn.carried : InPlaceOn k (D.keeping keeps code) code bare fun e => D.held5 keeps vec S k g (code e) := by
  intro π hπ e P ins junk s c t hR z hn hf
  obtain ⟨u, a, b, d⟩ := B.driven hπ e P ins junk s rfl hR z rfl hn hf (drives_on hR B.data.two fun _ => B.place)
  have v : noLeak (unhash u) = noLeak t := (noLeak_unhash u).trans b
  have l := lens_six (p := asking (code e)) hR (by rw [asking_entry B.source B.full (B.entry e)]; exact (B.source.entry _ (B.entry e)).2.1) hn
  rw [hR.lens.1, List.length_map] at l
  have fit : Lengths (ins.getD 0 []).length (ins.getD 1 []).length (unhash u) := (six_fit (B.store e) l).congr v
  have w : settle (ins.getD 0 [], ins.getD 1 []) (c.runOn k π fuel s) = unhash u ++ [.leak c.swept] := by
    rw [show c.runOn k π fuel s = _ from d, ← final_congr (noLeak_unhash u)]
    exact settle_ends _ _ fit _
  intro x
  rw [show x = _ from w]
  exact ⟨by rw [noLeak_append, v]; exact List.append_nil _, ((congrArg unhash a).trans (unhash_append ..)).symm⟩
theorem BuiltOn.permutes (hs : ∀ e, (code e).Sound5) : PermutesIn k (D.keeping keeps code) code bare := by
  refine ⟨D.keccak S k, fun e P ins junk s O hR' z hn => ?_⟩
  let c := (D.keeping keeps code).call code e P ins (fun _ => true) junk true
  have hR : c.Ready s ins := ⟨hR'.1, hR'.2, hR'.3, hR'.4, hR'.5, hR'.6, hR'.7, hR'.8, hR'.9, hR'.10⟩
  obtain ⟨hn', hf, -⟩ := asking_ok (hs e) hn
  obtain ⟨u, a, -, d⟩ := B.driven rfl e P ins junk s rfl hR z rfl hn' hf (drives_on hR B.data.two fun _ => B.place)
  obtain ⟨u', a', -, d'⟩ := B.driven rfl e P ins junk s rfl hR z rfl hn' hf
    (drives_real B.source B.data B.keyed.1.perm.look (fun _ h => (B.place h).1) hR rfl rfl O)
  cases List.append_cancel_right (a.symm.trans a')
  exact d'.trans (congrArg _ (d.symm.trans (runOn_ideal c false keccakF fuel s).symm))
end Small
