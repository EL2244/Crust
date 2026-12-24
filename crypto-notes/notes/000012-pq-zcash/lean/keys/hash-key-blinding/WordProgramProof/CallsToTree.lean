import WordProgramProof.ProverKit
/-! A run of the public calls is a run of the verifier's tree on single calls. -/
open Finset Classical
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum FinEnum.decEq
set_option linter.unusedSectionVars false
namespace TowerProofs.SlotPrograms
open FamilyFormats hiding lanes
open PT ReferenceVerifier ReferenceVerifier.GeneratorTree
open TowerProofs.KeccakPrograms (e lo hi lanes HI rdz iop)
attribute [local irreducible] instFintypeQ
variable {π : Par} {α β γ : Type} {s : Sh} (ω : (ro π).Ω) (D : Ent π → Prop)
/-- D holds every call that p makes on ω -/
def In : OP FamilyFormats.St (Ent π) α → Prop
  | .ret _ => True
  | .ask z k => D ((ro π).ans ω z) ∧ In (k ((ro π).ans ω z))
variable {ω D}
theorem in_bind {p : OP FamilyFormats.St (Ent π) α} {k : α → OP FamilyFormats.St (Ent π) β} : In ω D (p.bind k) ↔ In ω D p ∧ In ω D (k (p.run ((ro π).ans ω))) := by induction p <;> simp only [OP.bind, In, OP.run, true_and, and_assoc, *]
theorem in_log (p : OP FamilyFormats.St (Ent π) α) : ∀ Z, In ω (· ∈ (ro π).log ω p Z) p := by
  induction p with
  | ret => exact fun _ => trivial
  | ask _ k ih => exact fun _ => ⟨Ideal.sub_log _ _ (k _) _ (mem_insert_self ..), ih _ _⟩
theorem askL_in {ι} {p : ι → FamilyFormats.St} : ∀ l, In ω D (askL p l) → ∀ i ∈ l, D ((ro π).ans ω (p i))
  | _ :: l, h => List.forall_mem_cons.2 ⟨h.1, askL_in l (in_bind.1 h.2).1⟩
  | [], _ => nofun
theorem has {z} (k : kind π z ≠ 4) (m : D ((ro π).ans ω z)) : prim π D (z, ω (.inl z) 0) ∧ (rdc ((ro π).ans ω z).2).1 = ω (.inl z) 0 :=
  have := own_plain π k; ⟨⟨_, m, rfl, show ω (.inl (own π z).1) (own π z).2 = _ by rw [this]⟩, show ω (.inl (own π z).1) 0 = _ by rw [this]⟩
theorem srch_ok {z b} : ∀ n i, In ω D (srch z b n i) → ∃ j, D ((ro π).ans ω (z j)) ∧ (srch z b n i).run ((ro π).ans ω) = rdc ((ro π).ans ω (z j)).2
  | 0, i, h => ⟨i, h.1, rfl⟩
  | n + 1, i, ⟨a, h⟩ => by
    show ∃ j, _ ∧ OP.run _ (ite _ _ _) = _; change In _ _ (ite _ _ _) at h
    split_ifs at h ⊢; exacts [⟨i, a, rfl⟩, srch_ok n _ h]
theorem abs0 {w b i z} {c : Cell0 π} : In ω D (absorb w b 0 i z c) → ∃ n, D ((ro π).ans ω (stp c w i z n)) ∧ (absorb w b 0 i z c).run ((ro π).ans ω) = rdc ((ro π).ans ω (stp c w i z n)).2 := by rw [absorb]; exact srch_ok _ _
theorem ln_pt (l kd j n) {i} (h : i < 20) : ln (pt3 l kd j n) i = l.getD i 0 := by simp [ln, pt3, pnt, Fin.ofNat, Nat.mod_eq_of_lt (show i < 25 by omega), h.ne]
theorem rdz_stp (c : Cell0 π) (l i z n z') (t : Bool) : rdz (ln (stp c l i z n)) (s0.lanes 1 z' (min 16 (l.length - 16 * i)) t) 4 = ((l.drop (16 * i)).take 16).map e ++ if t then [e (stp c l i z n 20)] else [] := by
  have a : ∀ (y : ℕ → W), ∀ k ≤ 16, rdz y (s0.lanes 1 z' k t) 4 = (List.range k).map (fun i => e (y (4 + i))) ++ if t then [e (y 20)] else [] := fun y k u => by interval_cases k <;> cases t <;> rfl
  rw [a _ _ (min_le_left ..)]
  refine congrArg (· ++ _) (List.ext_getElem (by simp) fun k u v => ?_)
  rw [List.getElem_map, List.getElem_map, List.getElem_range, stp, ln_pt _ _ _ _ (by simp at u; omega), add_comm]; exact congrArg e (List.getD_eq_getElem (List.take ..) _ (by simpa using v))
theorem l25 (y) : (lanes y).length = 25 := List.length_ofFn
attribute [local irreducible] KeccakPrograms.lanes
theorem sz2 (v : Array Q) (z A y) : (v ++ rdz z A 4 ++ lanes y).size = v.size + A.countP (· = none) + 25 := by rw [sz_app, sz_app, (KeccakPrograms.rdz_ok ..).1, l25]
def evL : List ℕ → ℕ → List HI | [], _ => [] | L :: l, z => evS (2 * L) (s0.nblk (2 * L) - 1) 0 z ++ evL l (z + s0.nblk (2 * L))
def Qs (s : Sh) (l : List HI) : Prop := ∀ x ∈ l, ∃ i < s.t, ∃ r, x = .qry (i, 16 * (i % 4), s.d) r 20 (0, 0) [] 0 none
variable (D) (N : KFm π) (fm : N.X) (cap : List Q) (sd : Bn π) (rt : List FamilyFormats.St)
def G (l : List HI) (v : Array Q) (zs : List FamilyFormats.St) (d : Rows.D) (j : ℕ) (Ψ : (ℕ → Q) → Prop) : Prop :=
  ∃ a, Ex (prim π D) N fm (iop #[] (N.ncap fm) l v zs.length cap j sd) (some d) zs [rt] (cap.take 4, a) ∧ v.toList <+: a ∧ ∀ ρ, GeneratorTree.Ext a ρ → Ψ ρ
variable {D N fm cap sd rt} {l : List HI} {zs : List FamilyFormats.St} {d : Rows.D} {j : ℕ} {u : Tab (List W)}
theorem G.mono {v Ψ Φ} (h : G D N fm cap sd rt l v zs d j Ψ) (i : ∀ ρ, Ψ ρ → Φ ρ) : G D N fm cap sd rt l v zs d j Φ := h.imp fun _ x => ⟨x.1, x.2.1, fun ρ y => i ρ (x.2.2 ρ y)⟩
theorem seeds_go {p : AT π γ} : ∀ (A : List _) (v : Array Q) j, Ok (A.map .seed ++ l) v.size → (∀ v : Array Q, Ok l v.size → G D N fm cap sd rt l v zs d (j + A.length) fun ρ => Go u ρ sd l v.size (j + A.length) [] p) →
    G D N fm cap sd rt (A.map .seed ++ l) v zs d j fun ρ => Go u ρ sd (A.map .seed ++ l) v.size j [] p
  | [], v, _, o, h => h v o
  | _ :: A, v, j, o, h => by
    have n : (v ++ lanes (sd (.ofNat _ j))).size = v.size + 25 := by rw [sz_app, l25]
    obtain ⟨a, x, y, z⟩ := seeds_go A (v ++ lanes (sd (.ofNat _ j))) (j + 1) (by rw [n]; exact o) (by rw [add_assoc, add_comm 1]; exact h)
    rw [n] at z; exact ⟨a, x, .trans (by simp) y, fun ρ t => ⟨t.vals y (l25 _), z ρ t⟩⟩
theorem qry_go {col : ℕ → List W} (cl : ∀ i, (col i).length = 20) (r : ∀ i < s.t * 2 ^ s.d, ∃ z, rt[N.tq fm i]? = some z ∧ kind π z = 1 ∧ Path π (prim π D) (N.nb fm i) (N.ix fm i) (col i) (N.hh fm i) (d4 z (N.tp fm i))) :
    ∀ l (v : Array Q), Qs s l → Ok l v.size → G D N fm cap sd rt l v zs d j fun ρ => ∀ p : AT π γ, Go (some <| col ·) ρ sd [] 0 j [] p → Go (some <| col ·) ρ sd l v.size j [] p
  | [], v, _, _ => ⟨_, .ret, List.prefix_rfl, fun _ _ _ => id⟩
  | _ :: l, v, q, o => by
    obtain ⟨i, t, k, rfl⟩ := q _ (.head _)
    obtain ⟨b, o⟩ := Bool.and_eq_true_iff.1 o; replace b := of_decide_eq_true b
    generalize hx : KeccakPrograms.I (i, 16 * (i % 4), s.d) (KeccakPrograms.lo (v.getD k 0)) 0 = x
    have lw : (((col x).take 20).map e).length = 20 := by simp [cl]
    obtain ⟨a, y, w, z⟩ := qry_go cl r l (v ++ ((col x).take 20).map e) (fun _ m => q _ (.tail _ m)) (by rwa [sz_app, lw])
    obtain ⟨_, r1, r2, r3⟩ := r x (by
      rw [← hx]; refine Nat.lt_mul_of_div_lt ?_ (Nat.two_pow_pos _)
      simpa [KeccakPrograms.I, Nat.xor_div_two_pow, Nat.div_eq_of_lt (Nat.mod_lt _ (Nat.two_pow_pos _))] using t)
    refine ⟨a, by rw [iop, hx]; exact .read rfl r1 r2 r3 (by rw [if_neg (by simp [cl])]; exact y), .trans (by simp) w, fun ρ g p h => ⟨⟨col x, ?_, g.vals w lw⟩, by have := z ρ g p h; rwa [sz_app, lw] at this⟩⟩
    obtain ⟨_, rfl⟩ := w
    rw [g k (by simp; omega), ← hx]; simp [List.getD, List.getElem?_append_left, b]
variable (kf : π.kf = false)
include kf
theorem stp_ok {c : Cell0 π} {w i z n} (b : z < 2 ^ 16) (m : D ((ro π).ans ω (stp c w i z n))) : let x := stp c w i z n; let y := (rdc ((ro π).ans ω x).2).1
    IsStep π x ∧ jj π x = z ∧ prim π D (x, y) ∧ dig π x y = d4 y 0 :=
  have t := pt3_tag kf _ (show 1 < 256 by omega) z n; have h := has (t.1.trans_ne (by omega)) m
  ⟨⟨pt3_wf kf (by omega) (by simp [Rows.D.l]; omega) .., t.1⟩, t.2.1 b, h.2 ▸ h.1, if_neg (by simp [kf])⟩
theorem g_step {c : Cell0 π} {w i n A v Ψ} (a : N.ncap fm ≤ zs.length ∧ zs.length < 2 ^ 16) (m : D ((ro π).ans ω (stp c w i zs.length n))) : let x := stp c w i zs.length n; let y := (rdc ((ro π).ans ω x).2).1
    G D N fm cap sd rt l (v ++ rdz (ln x) A 4 ++ lanes y) (zs ++ [x]) (d4 y 0) j Ψ → G D N fm cap sd rt (.step A none :: l) v zs (d4 c.1 0) j fun ρ =>
      Ψ ρ ∧ rdz (ln x) A 4 = GeneratorTree.vals ρ v.size (A.countP (· = none)) ∧ lanes y = GeneratorTree.vals ρ (v.size + A.countP (· = none)) 25 := fun ⟨o, p, q, r⟩ => by
  obtain ⟨s1, s2, s3, s4⟩ := stp_ok kf a.2 m
  refine ⟨o, Ex.step (z := stp c w i _ n) (n'' := 0) s1 s2 s3 (if_neg (by omega)).symm fun c g => ?_, .trans (by simp) q, fun ρ t => ⟨r ρ t, t.vals (.trans (by simp) q) (KeccakPrograms.rdz_ok ..).1, by simpa [sz_app, (KeccakPrograms.rdz_ok ..).1] using t.vals q (l25 _)⟩⟩
  rw [g.1, s4, if_neg (by omega), List.append_nil]; rwa [List.length_append] at p
theorem absorb_go {w b} {Ψ : ℕ → (ℕ → Q) → Prop} : ∀ r i (c : Cell0 π) (v : Array Q) (zs : List FamilyFormats.St), N.ncap fm ≤ zs.length ∧ zs.length + r < 2 ^ 16 ∧ w.length ≤ 16 * (i + r + 1) → Ok (evS w.length r i zs.length ++ l) v.size → In ω D (absorb w b r i zs.length c) →
    let c' := (absorb w b r i zs.length c).run ((ro π).ans ω); (∀ (v : Array Q) z, z.length = zs.length + (r + 1) → Ok l v.size → G D N fm cap sd rt l v z (d4 c'.1 0) j (Ψ v.size)) →
    G D N fm cap sd rt (evS w.length r i zs.length ++ l) v zs (d4 c.1 0) j fun ρ => ∀ bf (p : AT π γ), p ≠ .rej → (∀ k n, Nx p (bf ++ (w.drop (16 * i)).map e) k → Ψ n ρ → Go u ρ sd l n j [] (k c')) → Go u ρ sd (evS w.length r i zs.length ++ l) v.size j bf p := fun r => by
  induction r with
  | zero =>
    intro i c v zs a o h
    obtain ⟨n, m, q⟩ := abs0 h
    rw [q]; intro c' k
    have t := cnt zs.length (min_le_left 16 (w.length - 16 * i)) true; have r := rdz_stp c w i zs.length n zs.length true
    rw [evS, List.singleton_append] at o ⊢
    generalize s0.lanes _ _ _ _ = A at *
    refine (g_step kf ⟨a.1, a.2.1⟩ m (k _ _ (by simp) (by rw [sz2]; exact o))).mono fun ρ ⟨x, y, z⟩ bf p g f => (if_pos (t.2.2 rfl)).mpr ⟨g, _, z, fun k' e' => f k' _ ?_ (sz2 .. ▸ x)⟩
    rw [r, t.1, List.take_of_length_le (by simp; omega), GeneratorTree.vals, Bool.toNat_true, List.range'_concat, List.map_append] at y
    rw [(List.append_inj' y (by rw [if_pos rfl, List.length_map, List.length_singleton, List.length_singleton])).1]; rwa [t.1, Bool.toNat_true, Nat.add_sub_cancel] at e'
  | succ r ih =>
    intro i c v zs a o h c' k
    have t := cnt zs.length (min_le_left 16 (w.length - 16 * i)) false; have q := rdz_stp c w i zs.length 0 zs.length false
    rw [evS, List.cons_append] at o ⊢
    generalize s0.lanes _ _ _ _ = A at *
    have := ih (i + 1) (rdc ((ro π).ans ω (stp c w i zs.length 0)).2) (v ++ rdz (ln (stp c w i zs.length 0)) A 4 ++ lanes (rdc ((ro π).ans ω (stp c w i zs.length 0)).2).1) (zs ++ [stp c w i zs.length 0])
    rw [List.length_append, sz2, List.length_singleton] at this
    refine (g_step kf ⟨a.1, by omega⟩ h.1 (this (by omega) o h.2 fun v z e => k v z (by omega))).mono fun ρ ⟨x, y, _⟩ bf p g f => (if_neg (by simp [t.2])).mpr (x _ p g fun k' n e' => f k' n ?_)
    rwa [← y, q, if_neg nofun, List.append_nil, List.append_assoc, ← List.map_append, mul_add, mul_one, ← List.drop_drop, List.take_append_drop] at e'
theorem sched_go {cid w h col} (nc : N.ncap fm = s.ncap) (z : ∀ (v : Array Q) zs d, Ok l v.size → G D N fm cap sd rt l v zs d j fun ρ => ∀ p : AT π γ, Go col ρ sd [] 0 j [] p → Go col ρ sd l v.size j [] p) {p L} (sh : Shp p L) :
    ∀ H c (v : Array Q) (zs : List FamilyFormats.St), (∀ n ∈ L, 0 < n ∧ n ≤ 128) → H.length % 2 = 0 ∧ zs.length = s.ncap + nb H ∧ zs.length + 16 * L.length < 2 ^ 16 → Ok (evL L zs.length ++ l) v.size → In ω D (plO (coR s cid w h) p H c) →
    (plO (coR s cid w h) p H c).run ((ro π).ans ω) ≠ none → G D N fm cap sd rt (evL L zs.length ++ l) v zs (d4 c.1 0) j fun ρ => ∀ V : AT π γ, Acc enc col p V → Go col ρ sd (evL L zs.length ++ l) v.size j [] V := by
  induction sh with
  | abort => exact fun _ _ _ _ _ _ _ _ n => (n rfl).elim
  | last => exact fun _ _ _ _ _ _ o _ _ => (z _ _ _ o).mono fun _ x V a => x V ⟨_, _, a⟩
  | @msg m k L _ ih =>
    intro H c v zs b a o i n
    have b0 := b _ (.head _); have lm : (lns m).length = 2 * m.length := by simp [lns, mul_comm]
    have q : s0.nblk (2 * m.length) = (2 * m.length + 15) / 16 := by simp only [NL.nblk, show s0.ML = 16 from rfl]; omega
    have e1 : coR s cid w h (H ++ [m]) c = .ret c := (if_neg (by simp)).trans (if_pos (by simp; omega))
    have e2 : coR s cid w h (H ++ [m] ++ [[]]) c = absorb (lns m) (s.bits (H.length / 2)) (s0.nblk (2 * m.length) - 1) 0 zs.length c := (if_neg (by simp)).trans ((if_neg (by simp; omega)).trans (by simp [a.2.1]))
    rw [plO, e1, OP.bind, plO, e2] at i n; rw [in_bind] at i; rw [run_bnd] at n
    rw [evL, List.append_assoc] at o ⊢; nth_rw 1 [← lm] at o; rw [show evS (2 * m.length) = evS (lns m).length by rw [lm]]
    simp only [List.length_cons] at a
    refine (absorb_go (u := col) (γ := γ) kf (Ψ := fun n ρ => ∀ V : AT π γ, Acc enc col (k ((absorb (lns m) (s.bits (H.length / 2)) (s0.nblk (2 * m.length) - 1) 0 zs.length c).run ((ro π).ans ω))) V → Go col ρ sd (evL L (zs.length + s0.nblk (2 * m.length)) ++ l) n j [] V) _ 0 c v zs (by omega) o i.1 fun v y t o => ?_).mono fun ρ x V g => x [] V (by rintro rfl; cases g) ?_
    · rw [show zs.length + s0.nblk (2 * m.length) = y.length by omega] at o ⊢
      exact ih _ _ _ v y (fun n m => b n (.tail _ m)) ⟨by simp; omega, by simp [nb] at a ⊢; omega, by omega⟩ o i.2 n
    rintro k' _ ⟨_, _, _, _, _, rfl, x1, x2⟩ y
    cases g with | send g =>
    rw [show enc m = [] ++ ((lns m).drop (16 * 0)).map e by simp [enc, lns, List.map_flatMap], x1] at g
    cases g with | send g =>
    rw [show enc [] = [] from rfl, x2] at g
    cases g with | coin g => exact y _ (g _)
theorem cap_go (J : π.J + 1 ≤ 2 ^ 16) (lw : Law π D) {w} {Ψ : _ → Prop} (b : N.ncap fm ≤ 2 ^ 16 ∧ w.length ≤ 16 * N.ncap fm) : ∀ r (c : Cell0 π) (zs : List FamilyFormats.St), zs.length + r + 1 = N.ncap fm → (∀ k < zs.length, ∃ (c : Cell0 π) (n : ℕ), zs[k]? = some (stp c w k k n)) →
    In ω D (absorb w 0 r zs.length zs.length c) → let c' := (absorb w 0 r zs.length zs.length c).run ((ro π).ans ω); D ((ro π).ans ω (seed π (d4 c'.1 0) 0)) →
    (∀ rt : List FamilyFormats.St, rt.length = N.ncap fm → (∀ k < rt.length, ∃ (c : Cell0 π) (n : ℕ), rt[k]? = some (stp c w k k n)) → ∃ a, Ex (prim π D) N fm (iop #[] (N.ncap fm) l #[] rt.length (w.map e) 0 c'.2) (some (d4 c'.1 0)) rt [rt] a ∧ Ψ a) →
    ∃ a, (∀ sd, Ex (prim π D) N fm (iop #[] (N.ncap fm) ((List.range' zs.length (r + 1)).map (fun j => .cap (s0.lanes 1 j (min 16 (w.length - 16 * j)) false)) ++ l) #[] zs.length ((w.take (16 * zs.length)).map e) 0 sd) (some (d4 c.1 0)) zs [] a) ∧ Ψ a := fun r => by
  have iv : ∀ {zs : List FamilyFormats.St} (c : Cell0 π) n, (∀ k < zs.length, ∃ (c : Cell0 π) (n : ℕ), zs[k]? = some (stp c w k k n)) → ∀ k < (zs ++ [stp c w zs.length zs.length n]).length, ∃ (c' : Cell0 π) (n' : ℕ), (zs ++ [stp c w zs.length zs.length n])[k]? = some (stp c' w k k n') := fun {zs} c n h k t => by
    by_cases x : k < zs.length; · rw [List.getElem?_append_left x]; exact h k x
    obtain rfl : k = zs.length := by simp at t; omega
    exact ⟨c, n, by simp⟩
  induction r with
  | zero =>
    intro c zs a v h
    obtain ⟨n, m, q⟩ := srch_ok _ _ h
    rw [absorb, q]; intro c' x k
    obtain ⟨s1, s2, s3, s4⟩ := stp_ok kf (by omega) m
    refine (k _ (by simpa using a) (iv c n v)).imp fun o => .imp_left fun p _ => Ex.step (z := stp c w _ _ n) s1 s2 s3 rfl fun y g => ?_
    have ow : ∀ q : Fin (π.J + 1), own π (seed π (d4 c'.1 0) q) = (seed π (d4 c'.1 0) 0, q) := fun q => have ⟨a1, a2, _, a4⟩ := seed_spec π (d4 c'.1 0) (j := q) (by omega); (dif_pos ⟨a1, a2.trans_lt q.2⟩).trans (Prod.ext a4 (Fin.ext a2))
    have o0 : ((ro π).ans ω (seed π (d4 c'.1 0) 0)).1 = seed π (d4 c'.1 0) 0 := congrArg (·.1) (ow 0)
    have o1 : ((ro π).ans ω (stp c w zs.length zs.length n)).1 = stp c w zs.length zs.length n := congrArg (·.1) (own_plain π (s1.2.trans_ne (by omega)))
    have : y.2 = c'.2 := funext fun q => g.2 q _ ⟨_, x, by rw [s4, ow]; exact o0, by rw [s4, ow]; exact (congrFun (lw _ _ m x (by rw [o0, o1, ← s4]; exact if_pos s1)) _).symm⟩
    rw [this, s4, if_pos a, rdz_stp, if_neg nofun, List.append_nil, ← List.map_append, ← List.take_add, List.take_of_length_le (by omega)]; rwa [List.length_append] at p
  | succ r ih =>
    intro c zs a v h c' x k
    obtain ⟨s1, s2, s3, s4⟩ := stp_ok kf (by omega) h.1
    have := ih (rdc ((ro π).ans ω (stp c w zs.length zs.length 0)).2) _ (by simp; omega) (iv c 0 v)
    rw [List.length_append] at this
    refine (this h.2 x k).imp fun o => .imp_left fun p _ => Ex.step (z := stp c w _ _ 0) s1 s2 s3 rfl fun y g => ?_
    rw [s4, if_neg (by omega), rdz_stp, if_neg nofun, List.append_nil, ← List.map_append, ← List.take_add]; exact p _
theorem lev_ok {col : ℕ → List W} {g} (n : s.t * 2 ^ s.d ≤ 2 ^ 16 ∧ s.d ≤ 16) (h : ∀ i < s.t * 2 ^ s.d, Path π (prim π D) 0 i (col i) 0 (g i)) : ∀ k, 2 * k ≤ s.d → In ω D (lev s g k) →
    ∀ i < s.t * 2 ^ s.d, i / 4 ^ k < s.t * 2 ^ (s.d - 2 * k) ∧ Path π (prim π D) 0 i (col i) k ((lev s g k).run ((ro π).ans ω) (i / 4 ^ k))
  | 0, _, _, i, t => by simpa [lev, OP.run] using ⟨t, h i t⟩
  | k + 1, b, y, i, t => by
    have a : i / 4 ^ (k + 1) < s.t * 2 ^ (s.d - 2 * (k + 1)) := Nat.div_lt_of_lt_mul (by rwa [show 4 = 2 ^ 2 from rfl, ← pow_mul, mul_left_comm, ← pow_add, Nat.add_sub_cancel' b])
    rw [lev, in_bind, in_bind, askN_eq] at y
    have p := (lev_ok n h k (by omega) y.1 i t).2
    rw [lev, run_bnd, run_bnd, OP.run, askN_eq]; generalize (lev s g k).run _ = f at p y
    have q := fun i => pt3_tag kf ((List.range 4).flatMap fun a => (f (4 * i + a)).l) (show 3 < 256 by omega) (k + 1) i
    rw [(askL_ok ω (p := nd f (k + 1)) (fun i => (q i).1.trans_ne (by omega)) _).1 _ (List.mem_range.2 a)]
    have := Path.node (z := nd f (k + 1) (i / 4 ^ (k + 1))) (nb := 0) (i := i) (w := col i) (h := k) ?_ (pt3_wf kf (by omega) (by simp [Rows.D.l]) ..) ?_ (has ((q _).1.trans_ne (by omega)) (askL_in _ y.2.1 _ (List.mem_range.2 a))).1
    · exact ⟨a, (if_neg (by simp [kf]) : dig π _ _ = _) ▸ this⟩
    · rw [← Nat.div_add_mod (i / 4 ^ k) 4, Nat.div_div_eq_div_mul, ← pow_succ] at p
      have := Nat.mod_lt (i / 4 ^ k) four_pos; generalize i / 4 ^ k % 4 = x at *; interval_cases x <;> exact p
    · have := Nat.div_le_self i (4 ^ (k + 1)); rw [cl, nd, (q _).1, (q _).2.1 (by omega), (q _).2.2, Nat.mod_eq_of_lt (by omega)]; rfl
end TowerProofs.SlotPrograms
