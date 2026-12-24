import Refine.GlazeNamed.Proof.Carried.Early.Tail
/-! # Commit -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical Function MeasureTheory
open Common (Bytes Fq q Prog Two Out Dig Pad Pair Seed fixed lawWith call sample)
open Common.Threshold (Command Forgery Adversary Config Log)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal Rules)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series Shape
variable {Y : Setup} {K : Calls Y} {g : Y.Tables} {pub : Public × Pair} {dealt : Party Y.ρ → Public × Ledger Y.G × Vault Y.G}
  {s : Hosted Y} {t : Notes Y} {c : Config Y.S} {i : Party Y.ρ} {S : Finset (Party Y.ρ)} {a : Seat Y}
set_option maxRecDepth 100000

theorem ev₀_commit (u : Streams.Supply (Γ := Y.G) Y.N) (os pair sent k z pk) {p : Glaze.Game.Rounds Y.G} {id S b r tape v} {B : Order Y.G}
    {w : Y.Store} (hr : p id = some r) (hu : u.tape = some tape) :
    ev₀ (α := Dig × (ℕ → Pad 11)) g i u os pair sent pk (op (.commit id S B b)) ((v, w), 0) p k z =
    (Y.N.read B.row pk.1.2 (Y.Δ.rest v.key S i) B.K (fun n => (w.listed (id, b * B.K + n)).map
      (·, g (.inl (.inl (.inr (.inl (.inr (.tossOut r.seed i (b * B.K + n))))))))) tape).map fun y =>
      (((((g (.inl (.inl (.inr (.inl (.inl (.padCommit id i b y.1)))))), padWith 0 fun n : Fin B.K => (y.2 n).elim 0 fun x =>
          JointTest.cellsAt B.rules.ten (Common.image pk.1.2 x.2) + g (.inl (.inl (.inr (.inl (.inl (.cellPad id i b y.1 n))))))),
        ({ v with seed := update v.seed (id, b) y.1 }, { w with
          drawn := fun x => if h : ∃ n : Fin B.K, x = (id, B.number b n) then y.2 h.choose else w.drawn x }),
        0), p), k), z) := by
  refine (ev₀_op g i u os pair sent p k z pk _ (.commit id S B b)).trans ?_
  rw [Streams.operate, ev₁_bind, ev₁_each (v := fun n : Fin B.K => (w.listed (id, b * B.K + n)).map
      (·, g (.inl (.inl (.inr (.inl (.inr (.tossOut r.seed i (b * B.K + n))))))))), PMF.pure_bind, ev₁_bind, ev₁_sample, hu, PMF.bind_map]
  · refine congrArg _ (funext fun y => ?_)
    simp only [Function.comp]
    rw [ev₁_bind, ev₁_ora, PMF.pure_bind, ev₁_bind, ev₁_each (v := fun n : Fin B.K => (y.2 n).elim 0 fun x =>
      JointTest.cellsAt B.rules.ten (Common.image pk.1.2 x.2) + g (.inl (.inl (.inr (.inl (.inl (.cellPad id i b y.1 n))))))), PMF.pure_bind]
    · rfl
    · intro n; cases y.2 n <;> rfl
  · intro n
    rw [ev₁_map, ev₁_ask]
    simp only [adapt, Glaze.Game.Ask.pool, hr]
    refine (congrArg _ (show _ = PMF.pure _ from rfl)).trans ((PMF.pure_map _ _).trans ?_)
    show PMF.pure (((_, _), _), _) = _
    unfold Order.number
    cases w.listed (id, b * B.K + n) <;> rfl

theorem handles_commit : Handles (· matches .commit _) := by
  intro Y K g pub dealt hg hk i a x hx hi s t c h
  obtain ⟨m, rfl⟩ : ∃ m, x = .commit m := by cases x <;> first | exact ⟨_, rfl⟩ | cases hx
  obtain ⟨B₀, e₀⟩ : ∃ B₀, B₀ = a.order 0 (s.file i a) := ⟨_, rfl⟩
  have X := K.reads g B₀ hg
  let O := programsFor (K.X g B₀) (dealt i) i a.1 B₀
  let Γ := Y.numbers (K.X g B₀) (dealt i).1 B₀
  let κ := keyFor (K.X g B₀) (dealt i) i a.1 B₀
  let T (seed : B32) (f : Flow) := (s.signers i a).onPool fun p => Run.keep p (p.commit (O f) Γ κ m (str seed))
  let H : Option (Except Abort Bytes × Signer) → Option Bytes × Hosted Y
    | some (y, σ') => (y.toOption, placed s i a σ') | none => (none, { s with broke := true })
  have hh : host K g dealt (.inr (.send i a (.commit m))) s = (Common.unif B32).bind fun seed => (overTail (T seed)).map H := by
    subst e₀
    rw [host, if_neg (not_not.2 hi)]
    refine congrArg _ (funext fun seed => congrArg (PMF.map · _) (funext fun y => ?_))
    rcases y with _ | ⟨_, _⟩ <;> rfl
  have no (n : ∀ p ∈ (s.signers i a).pool, ¬ ∃ b, Parse.all (do pure (← Parse.take 32, ← Parse.num 2)) m = .ok (p.id, b) ∧ b < p.blocks ∧
      p.state[b]! = .fresh ∧ p.toss.isSome) : host K g dealt (.inr (.send i a (.commit m))) s = .pure (none, placed s i a (s.signers i a)) := by
    rw [hh]
    refine (congrArg _ (funext fun seed => ?_)).trans (PMF.bind_const _ _)
    obtain ⟨e, he⟩ : ∃ e, ∀ f, T seed f = some (.error e, s.signers i a) := by
      rcases hp : (s.signers i a).pool with _ | p
      · exact ⟨_, fun f => by simp only [T, Signer.onPool, hp]; rfl⟩
      · obtain ⟨e, he⟩ := commit_stays (Γ := Γ) (κ := κ) (seed := str seed) (n p hp)
        exact ⟨e, fun f => by simp only [T, Signer.onPool, hp, Run.keep, he, Option.map_some]; rw [← hp]⟩
    rw [overTail_const he, PMF.pure_map]; rfl
  have P := (h.signers i a hi).2
  have P₀ := P
  rcases ep : t.pool i a with _ | ⟨id, B⟩
  · rw [Pooled, ep] at P
    refine couple_pure (none, placed s i a (s.signers i a), t, c) (no fun p hp => by rw [P] at hp; cases hp) ?_ (h.same i a [])
    unfold front
    simp only [if_neg (not_not.2 hi), ep]; rfl
  rw [Pooled, ep] at P
  obtain ⟨h', r, mm, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, z⟩ := P
  subst a7
  set B := h'.order
  obtain rfl : B₀ = { B with blocks := 0 } := e₀.trans (h.order hi ep).1
  set B₀ : Order Y.G := { B with blocks := 0 }
  obtain ⟨K0, -⟩ := rows_K (hk.rows B.row)
  replace K0 : 0 < B.K := K0
  have small {b} (hb : b < B.blocks) : b < 2 ^ 16 := by have : B.blocks * B.K < 2 ^ 16 := a11; nlinarith
  have ff : below g (front K.φ pub.1 (.inr (.send i a (.commit m))) t) c = (carried K.φ t i a.1 id B (.commit m)).elim (.pure ((none, t), c))
      fun y => (below g (stepAt i 0 (.inr (.other y))) c).map fun r => ((said K.φ B r.1, t), r.2) := by
    unfold front
    simp only [if_neg (not_not.2 hi), ep]
    cases carried K.φ t i a.1 id B _
    · rfl
    · exact (below_bind ..).trans (congrArg _ (funext fun _ => by simp; rfl))
  rcases ec : carried K.φ t i a.1 id B (.commit m) with _ | y
  · refine couple_pure (none, placed s i a (s.signers i a), t, c) (no fun p hp ⟨b, h1, hb, h3, _⟩ => ?_) (by rw [ff, ec]; rfl) (h.same i a [])
    rw [hp] at z
    refine anyOf_none (Option.map_eq_none_iff.1 ec) (.commit id b) ⟨?_, rfl, by rw [← z.named.2.2.2]; exact hb, fun w => ?_⟩
    · show m = _
      rw [commit_request h1, z.named.1]
    · rw [z.retired b w] at h3; cases h3
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 ec
  replace hy := anyOf_some hy
  cases y <;> try exact hy.1.elim
  rename_i id' b
  obtain ⟨hm, rfl, hb, nr⟩ := hy
  replace hm : m = str id' ++ two b := hm
  have parse {p : Pool} {H} (L : Live g H i a.1 B t (c.state i) id' h' r mm p) : Parse.all (do pure (← Parse.take 32, ← Parse.num 2)) m = .ok (p.id, b) := by
    have := Honest.head_app (f := fun id b => pure (id, b)) (s := []) (str_length id') (small hb) rfl
    rwa [hm, L.named.1, ← List.append_nil (str id' ++ two b)]
  rw [ff, ec, Option.elim_some, below_step g c h.corrupt i hi.1 0 (x := .other (.commit id' b, fun _ => none)) trivial rfl Bool.false_ne_true]
  simp only [innerStep, Sum.map_inr, step₂_commit, ev₂_map, ev₂_inner, Glaze.Game.control, a1,
    outward_plain _ (.commit id' b, fun _ => none) Bool.false_ne_true]
  by_cases ok : h'.tag ≠ none ∧ b < B.blocks ∧ h'.stage b = .fresh
  swap
  · simp only [B] at ok
    simp only [if_neg ok, ev₀_pure, PMF.pure_map, PMF.pure_bind, PMF.bind_const]
    refine couple_pure (none, placed s i a (s.signers i a), t, stepped c i 0 (.inr (.other (.commit id' b, fun _ => none))) (.inner (.inner .refused, none))
      (c.state i) c.shared) (no fun p hp ⟨b', h1, hb', h3, ht⟩ => ok ?_) rfl
      (h.onPool hi ep (.inl Bool.false_ne_true) (.refl ..) (.refl ..) rfl (h.signers i a hi).1 P₀)
    rw [hp] at z
    cases (parse z).symm.trans h1
    have sg := z.stages b hb'
    rw [h3] at sg
    refine ⟨fun e => ?_, hb, ?_⟩
    · have := z.tag.1
      rw [e] at this
      obtain ⟨_, x⟩ := Option.isSome_iff_exists.1 ht
      rw [x] at this; cases this
    · cases hst : h'.stage b <;> rw [hst] at sg <;> first | rfl | exact sg.elim
  rcases hp : (s.signers i a).pool with _ | p <;> rw [hp] at z
  · exact (ok.1 z.2.1).elim
  have hb' : b < p.blocks := by rw [z.named.2.2.2]; exact hb
  have sg := z.stages b hb'
  rw [ok.2.2] at sg
  rcases hs : p.state[b]! with _ | _ | _ | _ | _ <;> rw [hs] at sg <;> try exact sg.elim
  swap
  · rcases sg with sg | sg
    · exact (nr sg).elim
    · cases sg
  obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.1 ok.1
  obtain ⟨tt, ht, et⟩ := Option.map_eq_some_iff.1 (z.tag.1.symm.trans (congrArg _ hd))
  have lk := z.link
  rw [z.tag.2.1.1 (by rw [ht]; rfl)] at lk
  have seedE : str r.seed = tt.seed := (lk.2 tt ht).1.1
  have kk := h.keys i
  set st := c.state i
  set k := st.1.1.1.1.1
  set xr := Y.Δ.rest st.1.1.1.1.2.2.key a.1 i
  let W (n : ℕ) : Twist .spec := g (.inl (.inl (.inr (.inl (.inr (.tossOut r.seed i (b * B.K + n)))))))
  let q' (n : ℕ) : Option ((Entry × (Fin 257 → ℤ)) × Twist .spec) := (st.1.2.listed (id', b * B.K + n)).map (·, W n)
  let qs (n : Fin B.K) := q' n
  have law := law_committed (hk.rows B.row) (Y.shape B.row) k.1.2 xr qs
  let sh (n : ℕ) := Sample.shell p.fixed[b * B.K + n]!.j p.fixed[b * B.K + n]!.j' ((W n).shift.val, (W n).shift'.val)
  let dr (v : B32 × (Fin B.K → Option ((ℤ × ℤ × (Fin 257 → ℤ)) × Pair))) : List (Latent × Nonce) :=
    .ofFn fun n => back B.rules.ten k (sh n) ((v.2 n).getD default)
  let cm (sd : B32) : Dig := g (.inl (.inl (.inr (.inl (.inl (.padCommit id' i b sd))))))
  let xs (v : B32 × (Fin B.K → Option ((ℤ × ℤ × (Fin 257 → ℤ)) × Pair))) : ℕ → Pad 11 := padWith 0 fun n : Fin B.K =>
    (v.2 n).elim 0 fun x => JointTest.cellsAt B.rules.ten (Common.image k.1.2 x.2) + g (.inl (.inl (.inr (.inl (.inl (.cellPad id' i b v.1 n))))))
  let σ' (v) : Signer := { s.signers i a with pool := some (p.put b (.committed (dr v) (str v.1) (str (cm v.1)))) }
  have key (seed : B32) (f v j) (e : committed (Y.Δ.row B.row) (Y.shape B.row) k.1.2 xr qs (glue (g (.inl (.inr (.commit seed (id', i, b))))) f) 0 = some (v, j)) :
      T seed f = some (.ok (str (cm v.1) ++ padded B (xs v)), σ' v) ∧
      ∀ n, ∃ y, v.2 n = some y ∧ y.1.1 = (y.1.2.1 + 2 ^ 53) / 2 ^ 54 ∧ 0 ≤ y.1.2.1 ∧ y.1.2.1 < 2 ^ 69 := by
    have ef : stream (O f).H "glaze/commit" [str seed, p.id, two κ.id, two b] = glue (g (.inl (.inr (.commit seed (id', i, b))))) f := by
      rw [X.gives (.inr (.commit seed (id', i, b))) (small hb), z.named.1]
      funext n
      unfold glue
      split
      · exact (if_neg (by omega)).trans (congrArg _ (Nat.zero_add n).symm)
      · exact if_pos ⟨rfl, by omega⟩
    generalize glue (g (.inl (.inr (.commit seed (id', i, b))))) f = F at e ef
    replace e := Option.map_eq_some_iff.1 e
    obtain ⟨⟨L, j'⟩, e, ev⟩ := e
    obtain ⟨rfl, -⟩ := Prod.mk.inj ev
    rw [show List.ofFn qs = (List.range B.K).map q' from List.ext_getElem (by simp) fun n _ _ => by simp only [qs, List.getElem_ofFn, List.getElem_map, List.getElem_range],
      List.foldlM_map] at e
    obtain ⟨f1, f2, f3⟩ := fold_map (T := fun n a => (q' n).elim (some (none, a)) fun y =>
      (sampler (Y.Δ.row B.row) (Y.shape B.row) k.1.2 xr y.1 y.2 F a).map fun z => (some z.1, z.2)) (T' := fun n a => p.attempt (O f) κ tt.seed F (b * B.K + n) a) (fun n y => back B.rules.ten k (sh n) (y.getD default))
      (fun _ y => ∃ x, y = some x ∧ x.1.1 = (x.1.2.1 + 2 ^ 53) / 2 ^ 54 ∧ 0 ≤ x.1.2.1 ∧ x.1.2.1 < 2 ^ 69) (fun n hn u y ey => by
        obtain ⟨-, -, e', d', l1, l2, -, -, l3, -⟩ := sg.2 n hn
        obtain ⟨s1, rot, s2, s3, -⟩ := X.gives (.inl (.inr (.inl (.inr (.tossOut r.seed i (b * B.K + n)))))) (by have : B.blocks * B.K < 2 ^ 16 := a11; nlinarith)
        have hA : SameMatrix (matrixOf k.1.2) k := same_ntt k.1.2
        replace ey : (sampler (Y.Δ.row B.row) (Y.shape B.row) k.1.2 xr (e', d') (W n) F u).map (fun z => (some z.1, z.2)) = some y := by
          rw [show q' n = some ((e', d'), W n) from congrArg (Option.map _) l1] at ey; exact ey
        have se := sampler_eq (σ := Y.shape B.row) (e := e') (a := d') (w := W n) (split_rows _ (hk.rows B.row)) (cellOf B.rules.ten)
          (Play.holding (Y.Δ.row B.row) xr (Y.shape B.row xr e'.κ)) rfl hA s3
          (fixed := p.fixed[b * B.K + n]!) (by rw [l3]) (by rw [l3]) (by rw [l3]) F u
        replace ey := Option.map_eq_some_iff.1 (((congrArg _ se).trans (Option.map_map ..)).symm.trans ey)
        obtain ⟨w, ew, rfl⟩ := ey
        obtain ⟨c1, c2⟩ := committing_back (a := d') hA s3 (by rw [l3]) ew
        refine ⟨?_, _, rfl, rfl, c2⟩
        have sf : shifts (O f).H tt.seed κ.id (b * B.K + n) = ((W n).shift.val, (W n).shift'.val) := by
          rw [shifts, stream_other _ _ _ _ _ _ (by decide), ← seedE]; exact s1.symm
        have ex : (O f).expand tt.seed κ.id (b * B.K + n) = some rot := by rw [← seedE]; exact s2
        rw [Pool.attempt, ex, sf]
        simp only [Function.comp, Option.getD_some, sh, ← c1]
        rw [← ew, l2]
        simp only [O, programsFor, committing, kk.1.trans kk.2.1.symm, ← kk.2.2.1, Option.bind_eq_bind, Option.bind_some, B₀]
        generalize Nonce.build _ _ _ _ _ _ = o
        cases o <;> rfl) e
    have gd (n : Fin B.K) : L.getD n none = L[n.val]! := by rw [List.getD_eq_getElem?_getD, List.getElem!_eq_getElem?_getD]; rfl
    refine ⟨?_, fun n => by simpa only [gd] using f3 n n.isLt⟩
    have ed : ((List.range B.K).map fun n => back B.rules.ten k (sh n) (L[n]!.getD default)) = dr (string 32 F 0, fun n => L.getD n none) :=
      List.ext_getElem (by simp [dr]) fun n _ _ => by simp only [dr, gd, List.getElem_map, List.getElem_range, List.getElem_ofFn]
    have es : read F 0 32 = str (string 32 F 0) := rfl
    have ec : padCommit (O f).H p.id κ.id b (str (string 32 F 0)) = str (cm (string 32 F 0)) := by
      rw [padCommit, digest, stream_other _ _ _ _ _ _ (by decide), z.named.1]
      exact (X.gives (.inl (.inr (.inl (.inl (.padCommit id' i b _))))) (small hb)).symm
    rw [ed] at f1
    simp only [T, Signer.onPool, hp, Pool.commit, parse z, Honest.lift_bind, Pool.names, Honest.need_true (⟨trivial, hb'⟩ : _ ∧ _), hs, ht,
      orElse, Option.elim, ef, es, ec]
    refine congrArg (Option.map _) (show Run.keep p _ = some (_, _) from ?_)
    unfold Run.keep
    refine (congrArg (Option.map _) (History.run_bind.2 ⟨(_, _), run_option.2 f1, rfl⟩)).trans
      (congrArg some (Prod.ext (congrArg Except.ok (congrArg (str (cm (string 32 F 0)) ++ ·) ?_)) rfl))
    rw [padded_eq, ← (Honest.pack_flatMap _ B.K _ (cells_ok B _)).1]
    refine List.flatMap_congr fun n hn => congrArg _ ?_
    have hn : n < B.K := List.mem_range.1 hn
    obtain ⟨y, ey, -⟩ := f3 n hn
    have cp : padList B.rules.ten _ = cellPad (K.X g B₀).H (str id') i b (str (string 32 F 0)) n 1536 (width B.rules.ten) :=
      X.gives (.inl (.inr (.inl (.inl (.cellPad id' i b _ n))))) (small hb) (by have : B.blocks * B.K < 2 ^ 16 := a11; nlinarith)
    rw [cellPad, stream_other _ _ _ _ _ _ (by decide), ← cellPad, z.named.1]
    simp only [xs, padWith, dif_pos hn, dr, gd, at_ofFn _ ⟨n, hn⟩, ey, Option.elim_some, Option.getD_some, back, ← padList_add, cp]
    rfl
  rw [hh, PMF.map_bind]
  refine couple_bind _ fun seed _ => ?_
  let st' (v : B32 × (Fin B.K → Option ((ℤ × ℤ × (Fin 257 → ℤ)) × Pair))) : Y.S.State :=
    (((((k, st.1.1.1.1.2.1.staged id' h' b (.committed (cm v.1)), { st.1.1.1.1.2.2 with seed := update st.1.1.1.1.2.2.seed (id', b) v.1 }), st.1.1.1.2),
      st.1.1.2), { st.1.2 with drawn := fun x => if h : ∃ n : Fin B.K, x = (id', B.number b n) then v.2 h.choose else st.1.2.drawn x }), st.2)
  refine ⟨(beyond (committed (Y.Δ.row B.row) (Y.shape B.row) k.1.2 xr qs) (g (.inl (.inr (.commit seed (id', i, b)))))).map fun v =>
    (some (str (cm v.1) ++ padded B (B.read (xs v))), placed s i a (σ' v), t, stepped c i 0 (.inr (.other (.commit id' b, fun _ => none)))
      (.inner (.inner (.commit (cm v.1) (B.read (xs v))), none)) (st' v) c.shared), ?_, ?_, fun x ha => ?_⟩
  · rw [overTail_map law _ fun f v j e => (key seed f v j e).1, PMF.map_comp, PMF.map_comp]
    simp only [padded_read]; rfl
  · rw [if_pos ok, ev₀_bind, a5, ev₀_commit _ _ _ _ _ _ _ a2 rfl, PMF.bind_map]
    simp only [PMF.map_bind, PMF.bind_map, PMF.bind_bind, PMF.pure_bind, PMF.map_comp, Function.comp_def, ev₀_pure, PMF.pure_map]
    rfl
  · obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ha
    obtain ⟨f, j, e⟩ := beyond_mem law hv
    refine h.onPool hi ep (.inl Bool.false_ne_true) (.inner ⟨rfl, rfl, rfl⟩ fun x l => ⟨update_of_ne l .., rfl, rfl, rfl, fun n =>
      ⟨update_of_ne (fun e => l (Prod.mk.inj e).1) .., rfl, dif_neg fun ⟨_, e⟩ => l (Prod.mk.inj e).1⟩⟩) (.refl ..) rfl (h.signers i a hi).1 ?_
    rw [Pooled, ep]
    refine ⟨_, r, mm, update_self .., a2, a3, a4, a5, a6, rfl, a8, a9, a10, a11, a12, a13, a14, z.put hb' (by rw [ht]; rfl) nr rfl rfl rfl
      (fun b' l => update_of_ne (by simpa using l) ..) (fun b' l n hn => dif_neg fun ⟨n', e⟩ => number_ne l.symm hn n'.isLt (Prod.mk.inj e).2)
      (fun _ _ => rfl)
      ⟨sg, fun n hn => ?_, rfl, congrArg _ (update_self ..)⟩⟩
    have ex : ∃ n' : Fin B.K, (id', b * B.K + n) = (id', B.number b n') := ⟨⟨n, hn⟩, rfl⟩
    have ch : ex.choose = ⟨n, hn⟩ := Fin.ext (Nat.add_left_cancel (Prod.mk.inj ex.choose_spec).2).symm
    obtain ⟨y, ey, y1, y2⟩ := (key seed f v j e).2 ⟨n, hn⟩
    have dn : (dr v)[n]! = back B.rules.ten k (sh n) y := by simp only [dr, at_ofFn _ ⟨n, hn⟩, ey, Option.getD_some]
    rw [dn]
    refine ⟨(dif_pos ex).trans ?_, List.length_ofFn, y2⟩
    have fo : fn (List.ofFn y.1.2.2) = y.1.2.2 := funext (get_ofFn _)
    simp only [ch, ey, back, fo, pairOf_polys, ← y1]
    rfl

end Refine.Glaze.Play
