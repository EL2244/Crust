import Refine.Freshet.Witness.Host.Moves
import Refine.Freshet.Witness.Host.Bytes
/-! # The run of the honest coordinator -/
noncomputable section
namespace Refine.Freshet.Code
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Classical Function
open Refine.RangeKeys.Spec (cut pack zeros lagrange points numbers Expands)
open Refine.RangeKeys (Wide Gives)
open Refine.Nilas.Code (value value_ok sigOf Hashed)
open _root_.Freshet
variable [Lock] {Y : Setting}

theorem mem_pure {α : Type} {g : Y.Table} {p : Views.O Y.St α} {v r : α} (e : p = pure v) (h : r ∈ (Common.fixed g p).support) : r = v := by
  subst e; exact (PMF.mem_support_pure_iff ..).1 h
/-- Three parties make one move each. -/
theorem three {d m T p} {h : (y : Move Y) → State Y → Views.O Y.St (y.Reply × State Y)} {f : Party Y → Prog (Move Y) Move.Reply Said}
    {c e : ℕ} {σ : Option Bytes} {i j l : Party Y} (h1 : j ≠ i) (h2 : l ≠ i) (h3 : l ≠ j)
    (hf : ∀ u ∈ [i, j, l], ∀ s stage n, At d m T p s stage n → stage u = c →
      ∃ s' v, (f u).serve h s = pure (some (.ok (v, σ)), s') ∧ At d m T p s' (update stage u (c + 1)) (n + e))
    {s stage n} (hs : At d m T p s stage n) (hc : ∀ u ∈ [i, j, l], stage u = c) :
    ∃ s' stage' u v w, ([i, j, l].mapM f).serve h s = pure ([some (.ok (u, σ)), some (.ok (v, σ)), some (.ok (w, σ))], s') ∧
      At d m T p s' stage' (n + e + e + e) ∧ ∀ u ∈ [i, j, l], stage' u = c + 1 := by
  obtain ⟨s0, u, e0, g0⟩ := hf i (by simp) _ _ _ hs (hc _ (by simp))
  obtain ⟨s1, v, e1, g1⟩ := hf j (by simp) _ _ _ g0 (by rw [update_of_ne h1]; exact hc _ (by simp))
  obtain ⟨s2, w, e2, g2⟩ := hf l (by simp) _ _ _ g1 (by rw [update_of_ne h3, update_of_ne h2]; exact hc _ (by simp))
  refine ⟨s2, _, u, v, w, ?_, g2, ?_⟩
  · simp only [List.mapM_cons, List.mapM_nil, serve_seq, e0, e1, e2, pure_bind, serve_pure]
  · simp [update_of_ne h1.symm, update_of_ne h2.symm, update_of_ne h3.symm]
/-- The three moves of the dealing. -/
theorem dealing (ok : Y.Ok) (c : Y.count = 1) (v : Y.views = 1) (g : Y.Table) (a : Rho × Mat) {r1 r2 r3}
    (h1 : r1 ∈ (Common.fixed g (Views.step Y.St a (.key 0 0 0) .empty)).support)
    (h2 : r2 ∈ (Common.fixed g (Views.step Y.St a (.table 0 0) r1.2)).support)
    (h3 : r3 ∈ (Common.fixed g (Views.step Y.St a (.deal 0 0) r2.2)).support) : Shaped r3.2 ∧
    Ready (Y := Y) (fun κ => (r3.2.keys κ).isSome) (fun κ => (r3.2.nonces κ 0).isSome) (fun p => (r3.2.locks p).isSome) ∧
    ∃ t, keyBytes Y a (fun _ => r1.1.map (·.1)) = (PK.of a t).encode ∧
      keyBytes Y a (fun κ => (r3.2.keys κ).map (·.t)) = (PK.of a t).encode := by
  have cap : 0 < Y.S.cap := (Dealt.count_ok ok.1 ok.2.2.2.2).1
  refine ⟨((shaped_empty.step ok g a _ _ h1).step ok g a _ _ h2).step ok g a _ _ h3, ?_⟩
  have k1 := Dealt.leaves_fixed (P := fun r : (Views.Move.key (St := Y.St) 0 0 0).Reply × Views.State Y.St =>
    (r.2.keys 0).isSome ∧ r.1.map (·.1) = (r.2.keys 0).map (·.t) ∧ (∀ n, r.2.nonces 0 n = none) ∧ r.2.locks 0 = none) (by
      rw [Views.step, if_pos ⟨by show 0 < Y.count; omega, rfl⟩]
      exact fun _ _ => ⟨rfl, rfl, fun _ => rfl, rfl⟩) g _ h1
  obtain ⟨k1, k2, k3, k4⟩ := k1
  have n1 := Dealt.leaves_fixed (P := fun r : (Views.Move.table (St := Y.St) 0 0).Reply × Views.State Y.St =>
    r.2.keys = r1.2.keys ∧ (r.2.nonces 0 0).isSome ∧ r.2.locks = r1.2.locks) (by
      rw [Views.step, if_pos ⟨k1, k3⟩]
      refine fun _ _ => ⟨rfl, ?_, rfl⟩
      simp only [update_self]
      rw [dif_pos cap]; rfl) g _ h2
  have l1 := Dealt.leaves_fixed (P := fun r : Bool × Views.State Y.St =>
    r.2.keys = r2.2.keys ∧ r.2.nonces = r2.2.nonces ∧ (r.2.locks 0).isSome) (by
      rw [Views.step, if_pos (by rw [n1.2.2, k4])]
      exact fun _ => ⟨rfl, rfl, rfl⟩) g _ h3
  have k5 : r3.2.keys = r1.2.keys := l1.1.trans n1.1
  refine ⟨⟨fun κ hκ => ?_, fun p hp => ?_⟩, ((r1.2.keys 0).map (·.t)).getD 0, ?_, ?_⟩
  · obtain rfl : κ = 0 := by omega
    exact ⟨by rw [k5]; exact k1, by rw [l1.2.1]; exact n1.2.1⟩
  · obtain rfl : p = 0 := by omega
    exact l1.2.2
  · simp only [keyBytes, c, k2, List.range_one, List.flatMap_singleton]
  · simp only [keyBytes, c, k5, List.range_one, List.flatMap_singleton]
theorem mem_dealer {g : Y.Table} {a y s r} (h : r ∈ (Common.fixed g (dealer a y s)).support) :
    ∃ u ∈ (Common.fixed g (Views.step Y.St a y s.model)).support, r = (u.1, { s with model := u.2 }) := by
  obtain ⟨u, h1, h2⟩ := (PMF.mem_support_bind_iff ..).1 (Refine.Nilas.Code.fixed_bind g _ _ ▸ h)
  exact ⟨u, h1, (PMF.mem_support_pure_iff ..).1 h2⟩

theorem honest_runs {S : ShortLived.Signer} (hw : Wide) (c1 : 1 ≤ S.cap) (c2 : S.cap ≤ 1024) (C : Calls (small S lax)) (g) (a : Rho × Mat)
    {x} {key : Fin 4 → Bytes} (hx : SettingIs x ⟨4⟩) (hE : Expands (.ofFn a.1 ++ zeros 1920)) (inj : Injective key)
    (hk : ∀ i, (key i).length = 1952 ∧ fix 32 (key i) ≠ a.1) :
    ∀ r ∈ (Common.fixed g ((honest S lax a (List.ofFn key).flatten).serve (@host _ (small S lax) (C.X (C.O g a)) x a fun i => (key i, ()))
      ⟨.empty, none, fun _ => none, [], [], False, false⟩)).support,
      r.1.length = 10 ∧ (∀ y ∈ r.1, ∃ v, y = some (.ok v)) ∧ r.2.broke = false ∧ r.2.votes.length = 6 := by
  intro r hr
  have ok : (small S lax).Ok := small_ok c1 c2
  let _ : Ext := C.X (C.O g a)
  have U : Under (C.X (C.O g a)) (C.O g a) x (small S lax).s := ⟨hw, C.runs g a, hx⟩
  have hs : ∀ sk b, (small S lax).K.sign sk b = pure (some (zeros 3309)) := fun _ _ => rfl
  have bind {α β : Type} (p : Views.O (small S lax).St α) (c : α → Views.O (small S lax).St β) :
    Common.fixed g (p >>= c) = (Common.fixed g p).bind fun a => Common.fixed g (c a) := Refine.Nilas.Code.fixed_bind g p c
  simp only [honest, move, serve_seq, serve_call, bind, PMF.mem_support_bind_iff] at hr
  obtain ⟨r1, h1, r2, h2, r3, h3, r4, h4, r5, h5, r6, h6, r7, h7, r8, h8, hr⟩ := hr
  obtain ⟨u1, g1, rfl⟩ := mem_dealer h1
  obtain ⟨u2, g2, rfl⟩ := mem_dealer h2
  obtain ⟨u3, g3, rfl⟩ := mem_dealer h3
  clear h1 h2 h3
  dsimp only at *
  obtain ⟨shaped, ready, t, e1, e2⟩ := dealing ok (small_count c1) rfl g a g1 g2 g3
  obtain ⟨m, hm, e4⟩ := host_enrol hw C g a hx inj fun i => (hk i).1
  obtain rfl := mem_pure (e4 _ rfl) h4
  have lp : (PK.of a t).encode.length = 1952 := by
    rw [PK.encode_form, List.length_append, bitPack, List.length_ofFn, List.length_ofFn]
  have hp : Expands (PK.of a t).encode := by rewrite [PK.encode_form]; exact expands_seed hE
  let pk := keyBytes (small S lax) a fun _ => u1.1.map (·.1)
  rw [← show pk = _ from e1] at lp hp e2
  obtain ⟨T, read, terms, place⟩ := read_oneTable (K := lax) c1 c2 (C.O g a) lp hp
  obtain ⟨t1, t2, t3, t4, t5, -⟩ := read_entries ok read terms
  have lt : T.tab.length = 64 := by rw [t5]; exact List.length_ofFn
  have L : Laid a u3.2 T := ⟨ok, t1, t2, lt, shaped, ready, by rw [e2]; exact terms, t4⟩
  have lx := oneTable_length (S := S) (K := lax) lp
  obtain ⟨x1, x2⟩ := slice_bytes (b := oneTable S lax pk) (by omega)
  obtain ⟨m1, m2⟩ := slice_bytes (b := zeros 8 ++ [1, 1]) (by decide)
  have m2 : (slice (zeros 8 ++ [1, 1])).val.length < 2 ^ 60 := by rw [m2]; decide
  rw [← m1] at place
  have d1 : (1 : Fin 4) ≠ 0 := by decide
  have d2 : (2 : Fin 4) ≠ 0 := by decide
  have d3 : (2 : Fin 4) ≠ 1 := by decide
  have honest : ∀ u ∈ [(0 : Fin 4), 1, 2], u ∉ ({3} : Finset (Fin 4)) := by decide
  obtain ⟨s5, st5, _, _, _, e5, a5, c5⟩ := three (Y := small S lax) (e := 0) (σ := some (zeros 3309))
    (f := fun i => call (Move.hold i (slice (oneTable S lax pk)) ⟨0, 0, 0⟩)) d1 d2 d3
    (fun u hu s stage n h c => by
      obtain ⟨s', e, h'⟩ := h.hold (k := fun i => (key i, ())) U hs L (by unfold Short; omega) (x1.symm ▸ read) Nat.one_pos (honest u hu) c
      exact ⟨s', _, (serve_call ..).trans e, h'⟩)
    (s := ⟨u3.2, some m, fun _ => none, [], [], False, false⟩) (stage := fun _ => 0) (n := 0)
    ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ h => absurd rfl h⟩ fun _ _ => rfl
  obtain rfl := mem_pure e5 h5
  obtain ⟨s6, st6, v0, v1, v2, e6, a6, c6⟩ := three (Y := small S lax) (e := 1) (σ := some (zeros 3309))
    (f := fun i => call (Move.notarize i (slice (zeros 8 ++ [1, 1])))) d1 d2 d3
    (fun u hu s stage n h c => by
      obtain ⟨s', v, e, h'⟩ := h.notarize (k := fun i => (key i, ())) U hs L (C.tables g a) m2 place c
      exact ⟨s', v, (serve_call ..).trans e, h'⟩) a5 c5
  obtain rfl := mem_pure e6 h6
  have e7 : r7 = (fix 64 T.tab, s6) := by
    rw [t5]
    exact ((PMF.mem_support_pure_iff ..).1 h7).trans (congrArg (·, s6) (C.tables g a (.g (.table _ _)) rfl).symm)
  subst e7
  generalize hφ : List.map (β := F) _ [0, 1] = φ at h8
  have lφ : φ.length = 2 := by rw [← hφ]; rfl
  have lr : (zeros 3309 ++ (zeros 3309 ++ (zeros 3309 ++ []))).length = 3309 * 3 := by
    simp only [zeros, List.length_append, List.length_replicate, List.length_nil]
  have pass := claim_passes (C.O g a) (m := membersOf m) ((congrArg List.length hm).trans (flatten_length fun i => (hk i).1)) (fun i hi b σ l => by
    rw [lax_verify, show (membersOf m).keys = _ from hm]
    exact ⟨(keyAt_flatten (fun i => (hk i).1) ⟨i, hi⟩).symm ▸ (hk _).2, l⟩) (bytes (slice (zeros 8 ++ [1, 1])).val) lt lφ lr
  rw [Spec.salt, ← Dealt.ofFn_bytesG, Spec.digest, ← Dealt.ofFn_bytesG] at pass
  generalize hb : T.tab ++ encs φ ++ listHead ⟨4⟩ [1, 2, 3] ++ (zeros 3309 ++ (zeros 3309 ++ (zeros 3309 ++ []))) = b at pass
  have lb : b.length < 2 ^ 32 := by
    rw [← hb, List.length_append, lr, List.length_append, List.length_append, lt, encs_length, lφ]; decide
  obtain ⟨s8, st8, _, _, _, e8, a8, -⟩ := three (Y := small S lax) (e := 1) (σ := none)
    (f := fun i => call (Move.finalize i (slice (zeros 8 ++ [1, 1])) (slice b))) d1 d2 d3
    (fun u hu s stage n h c => by
      obtain ⟨s', v, e, h'⟩ := h.finalize (k := fun i => (key i, ())) U
        ((congrArg List.length hm).trans (flatten_length fun i => (hk i).1)) L (C.tables g a) m2 place ((slice_bytes lb).1.symm ▸ pass) c
      exact ⟨s', v, (serve_call ..).trans e, h'⟩) a6 c6
  rw [← ofFn_fix _ _ lt] at hb
  subst hb
  obtain rfl := mem_pure e8 h8
  obtain rfl := (PMF.mem_support_pure_iff ..).1 hr
  exact ⟨rfl, by simp, a8.whole, a8.votes⟩

end Refine.Freshet.Code
