import Refine.NunatakCores.Proof.Keygen
import Refine.NunatakCores.Witness.Keys
import Refine.NunatakCores.Witness.Views
/-! # Holders and coordinators of a key generation exist, and a holder joins -/
noncomputable section
namespace Refine.NunatakCores.Keygen
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Classical
open Refine.NunatakCores.Proof Refine.SeedEngine.Batch.Proof
open seed_engine (Abort)
open seed_engine.program (Plan Wire Public Form Family)
open seed_engine.keys (Terms Keys)
open nunatak_cores.profile (Profile)
open Common (Bytes)
open Fips204 (Rq ml65 real expandA matrixVectorNTT ntt intt)
open Refine.Mldsa (vq rq AllRed IsMatrix used matrixOf)
open Build (word set vec)

/-- The coordinator starts under each row. -/
theorem hosts_met [nunatak_cores.Ext] (W : Words64) {p : Profile} (h : Row p) {t : Terms} (hs : Serves t p) (setup : Array U8 64#usize) :
    ∃ g P, Hosts g P (true, none) := by
  obtain ⟨r, -, hr⟩ := spec_imp_exists ((hosting_holds W).1 p t setup)
  cases r with
  | Ok g => exact ⟨g, hr.2.2.2⟩
  | Err _ => exact absurd ⟨h, hs⟩ hr.2
/-- A holder that waits takes the request that lists its salt at all places. -/
theorem takes_request [nunatak_cores.Ext] (W : Words64) (aes : Cipher) {g P s k} (H : Stands g P ⟨some (s, P), none, polys 5 [], polys 6 []⟩)
    (e2 : g.terms = k.terms) (e3 : g.me = k.me) (e4 : bytes g.setup.val = Seal.delta k) (e5 : s.setup = k.«name») (e6 : printOf k = saltPrint s)
    (z : g.profile.sealed = k.«seal».isSome) : ∃ (b : Slice U8) (out : Bytes) (x' : Holder), step aes k (names g.layout)
      ⟨some (s, P), none, polys 5 [], polys 6 []⟩ (bytes g.setup.val) (bytes b.val) = .ok (.ok out, x') ∧ x'.run.isSome := by
  have hj : k.me.val < k.terms.n.val := e2 ▸ e3 ▸ H.plan.2
  have F := H.plan.1.facts
  have ok := ((programs_holds W _ _).2 P _ H.plan.1).1.plain
  have tm : P.terms = k.terms := F.terms.1.trans e2
  have tg : ∀ a b c d, targets ⟨a, b, P.parties.preparers, P.parties.outsiders, c, d⟩ = members (preparers P ||| P.parties.outsiders.val) := by
    intro a b c d; ext i; simp only [targets, Finset.mem_union, mem_members, Nat.testBit_or, Bool.or_eq_true, preparers]; tauto
  have n31 : k.terms.n.val ≤ 31 := (e2 ▸ F.terms.2).2.2.1
  have m : k.me.val ∈ members (preparers P ||| P.parties.outsiders.val) := by
    rw [F.parties.1, F.parties.2, Nat.or_zero, ← H.plan.1.2.1.1, e2]
    exact mem_members.2 ⟨by omega, by simp [hj]⟩
  have c := members_le (preparers P ||| P.parties.outsiders.val)
  have big := @usize_big
  let q : seed_engine.name.Request := ⟨s.kid, k.«name», P.parties.preparers, P.parties.outsiders, .new U8,
    .from (List.replicate (members (preparers P ||| P.parties.outsiders.val)).card s.bytes) (by simp; omega)⟩
  have sl : q.salts.val = List.replicate (members (preparers P ||| P.parties.outsiders.val)).card s.bytes := alloc.vec.Vec.from_val ..
  have A : Refine.SeedEngine.Admits q k s := by
    refine ⟨⟨rfl, e5.symm, rfl, by simp [q, F.parties.2, members], fun i a => ?_, ?_, tm ▸ ok.parties.2.2.1, ?_⟩, ?_⟩
    · rw [tg] at a; exact tm ▸ Finset.mem_range.1 (members_subset ok.parties.1 a)
    · rw [tg]; exact m
    · rw [tg, sl, List.length_replicate]
    · rw [sl, List.getElem?_replicate, if_pos]
      rw [Refine.SeedEngine.place, tg]
      exact Finset.card_lt_card (Finset.filter_ssubset.2 ⟨_, m, lt_irrefl _⟩)
  have formed : Formed q := ⟨by simp [q], A.1.2.2.2.2.2.2.2⟩
  have ex : ∃ r, Formed r ∧ requestBytes r = requestBytes q := ⟨q, formed, rfl⟩
  have rq : request (requestBytes q) = some q := by
    rw [request, dif_pos ex, (requestBytes_inj (x := []) (x' := []) ex.choose_spec.1 formed (by rw [ex.choose_spec.2])).1]
  obtain ⟨y, hy⟩ : ∃ y, Batch.start k s q [] P = .ok y := ⟨_, if_pos ⟨A, tm, rfl, rfl, e6, ((programs_holds W _ _).2 P _ H.plan.1).2.2.2.2 k z⟩⟩
  refine ⟨.from (unbytes (requestBytes q)) (by simp [requestBytes_length, sl, q]; omega), y.2, ⟨none, some y.1, polys 5 [], polys 6 []⟩, ?_, rfl⟩
  unfold step
  dsimp only
  rw [if_neg (not_not.2 e4.symm), Slice.from_val, bytes_unbytes, join, rq]
  dsimp only
  rw [if_neg (by simp [q]), hy]
  rfl
/-- Each holder starts, and takes the request that lists its salt at all places. -/
theorem joins_met [nunatak_cores.Ext] (W : Words64) {p : Profile} (h : Row p) (z : p.sealed = false) {t : Terms} (ht : Valid t) (hs : Serves t p)
    (aes : Cipher) (j : Usize) (hj : j.val < t.n.val) : ∃ g P x k b out x', Stands g P x ∧ x.run = none ∧ g.me = j ∧ Fit k ∧
    step aes k (names g.layout) x (bytes g.setup.val) b = .ok (.ok out, x') ∧ x'.run.isSome := by
  obtain ⟨d, kems, few, lists⟩ := Witness.listed t ht
  obtain ⟨k, hk, et, rfl, o⟩ := Witness.ran { t with holders := d } ht j hj
  obtain ⟨r, -, hr⟩ := spec_imp_exists (starts_holds W p k none kems (Array.repeat 96#usize 1#u8) hk.either few)
  cases r with
  | Err _ => exact absurd ⟨⟨o, et ▸ lists⟩, hk.plain, z, h, et ▸ hs⟩ hr.2
  | Ok a =>
  obtain ⟨-, -, -, P, s, H, e1, e2, e3, e4, -, -, e5, e6, -⟩ := hr
  obtain ⟨b, out, x', e, r⟩ := takes_request W aes H e2 e3 (by rw [e4, Seal.delta, hk.plain]; rfl) (e5.2 ⟨1#u8, by simp, by simp⟩)
    (by simp [printOf, saltPrint, hk.plain, e6])
    (by simp [e1, z, hk.plain])
  exact ⟨a.1, P, _, k, _, out, x', H, rfl, e3, hk, e, r⟩
/-- Terms serve the row of two among three. -/
theorem served : Row Witness.twoOfThree ∧ Valid (Refine.SeedEngine.Witness.terms 3#usize 1#usize 1#usize) ∧
    Serves (Refine.SeedEngine.Witness.terms 3#usize 1#usize 1#usize) Witness.twoOfThree :=
  ⟨Witness.row, by simp [Valid, Refine.SeedEngine.Witness.terms], rfl, rfl, rfl⟩

end Refine.NunatakCores.Keygen
