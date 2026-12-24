import Refine.Glaze.Proof.Carried.Early.Tail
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
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series number
variable {Y : Setup} {K : Calls Y} {g : Y.Tables} {pub : Public × Pair} {dealt : Party Y.ρ → Public × Ledger Y.G × Vault Y.G}
  {s : Hosted Y} {t : Notes Y} {c : Config Y.S} {i : Party Y.ρ} {S : Finset (Party Y.ρ)}
set_option maxRecDepth 100000

theorem ev₀_commit (u : Streams.Supply (Γ := Y.G) Y.N) (os pair sent k z pk) {p : Glaze.Game.Rounds Y.G} {id S b r tape v}
    {w : Draws.Store (Γ := Y.G) (routine Y.ρ Y.shape).draws} (hr : p id = some r) (hu : u.tape = some tape) :
    ev₀ (α := Dig × Glaze.Game.Block Y.G (Pad 10)) g i u os pair sent pk (op (.commit id S b)) ((v, w), 0) p k z =
    (Y.N.read pk.1.2 (Y.Δ.rest v.key S i) (fun n => (w.listed (id, b * Y.ρ.K + n)).map
      (·, g (.inl (.inr (.inl (.inr (.tossOut r.seed i (b * Y.ρ.K + n)))))))) tape).map fun y =>
      (((((g (.inl (.inr (.inl (.inl (.padCommit id i b y.1))))), fun n => (y.2 n).elim 0 fun x =>
          JointTest.cells (Common.image pk.1.2 x.2) + g (.inl (.inr (.inl (.inl (.cellPad id i b y.1 n)))))),
        ({ v with seed := update v.seed (id, b) y.1 }, { w with
          drawn := fun x => if h : ∃ n : Fin Y.ρ.K, x = (id, Glaze.Game.number (Γ := Y.G) b n) then y.2 h.choose else w.drawn x }),
        0), p), k), z) := by
  refine (ev₀_op g i u os pair sent p k z pk _ (.commit id S b)).trans ?_
  rw [Streams.operate, ev₁_bind, ev₁_each (v := fun n => (w.listed (id, b * Y.ρ.K + n)).map
      (·, g (.inl (.inr (.inl (.inr (.tossOut r.seed i (b * Y.ρ.K + n)))))))), PMF.pure_bind, ev₁_bind, ev₁_sample, hu, PMF.bind_map]
  · refine congrArg _ (funext fun y => ?_)
    simp only [Function.comp]
    rw [ev₁_bind, ev₁_ora, PMF.pure_bind, ev₁_bind, ev₁_each (v := fun n => (y.2 n).elim 0 fun x =>
      JointTest.cells (Common.image pk.1.2 x.2) + g (.inl (.inr (.inl (.inl (.cellPad id i b y.1 n)))))), PMF.pure_bind]
    · rfl
    · intro n; cases y.2 n <;> rfl
  · intro n
    rw [ev₁_map, ev₁_ask]
    simp only [adapt, Glaze.Game.Ask.pool, hr]
    refine (congrArg _ (show _ = PMF.pure _ from rfl)).trans ((PMF.pure_map _ _).trans ?_)
    show PMF.pure (((_, _), _), _) = _
    unfold Glaze.Game.number
    cases w.listed (id, b * Y.G.ρ.K + n) <;> rfl

theorem handles_commit : Handles (· matches .commit _) := by
  intro Y K g pub dealt hg hk i S x hx hi s t c h
  obtain ⟨m, rfl⟩ : ∃ m, x = .commit m := by cases x <;> first | exact ⟨_, rfl⟩ | cases hx
  have X := K.reads g 0 hg
  let O := programsFor (K.X g 0) (dealt i) i S
  let Γ := Y.numbers (K.X g 0) (dealt i).1
  let κ := keyFor (K.X g 0) (dealt i) i S
  let T (seed : B32) (f : Flow) := (s.signers i S).onPool fun p => Run.keep p (p.commit (O f) Γ κ m (str seed))
  let H : Option (Except Abort Bytes × Signer) → Option Bytes × Hosted Y
    | some (y, σ') => (y.toOption, placed s i S σ') | none => (none, { s with broke := true })
  have hh : host K g dealt (.inr (.send i S (.commit m))) s = (Common.unif B32).bind fun seed => (overTail (T seed)).map H := by
    rw [host, if_neg (not_not.2 hi)]
    refine congrArg _ (funext fun seed => congrArg (PMF.map · _) (funext fun y => ?_))
    rcases y with _ | ⟨_, _⟩ <;> rfl
  have no (n : ∀ p ∈ (s.signers i S).pool, ¬ ∃ b, Parse.all (do pure (← Parse.take 32, ← Parse.num 2)) m = .ok (p.id, b) ∧ b < p.blocks ∧
      p.state[b]! = .fresh ∧ p.toss.isSome) : host K g dealt (.inr (.send i S (.commit m))) s = .pure (none, placed s i S (s.signers i S)) := by
    rw [hh]
    refine (congrArg _ (funext fun seed => ?_)).trans (PMF.bind_const _ _)
    obtain ⟨e, he⟩ : ∃ e, ∀ f, T seed f = some (.error e, s.signers i S) := by
      rcases hp : (s.signers i S).pool with _ | p
      · exact ⟨_, fun f => by simp only [T, Signer.onPool, hp]; rfl⟩
      · obtain ⟨e, he⟩ := commit_stays (Γ := Γ) (κ := κ) (seed := str seed) (n p hp)
        exact ⟨e, fun f => by simp only [T, Signer.onPool, hp, Run.keep, he, Option.map_some]; rw [← hp]⟩
    rw [overTail_const he, PMF.pure_map]; rfl
  have P := (h.signers i S hi).2
  have P₀ := P
  rcases ep : t.pool i S with _ | ⟨id, B⟩
  · rw [Pooled, ep] at P
    refine couple_pure (none, placed s i S (s.signers i S), t, c) (no fun p hp => by rw [P] at hp; cases hp) ?_ (h.same i S [])
    unfold front
    simp only [if_neg (not_not.2 hi), ep]; rfl
  rw [Pooled, ep] at P
  obtain ⟨h', r, mm, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, z⟩ := P
  obtain ⟨K0, -⟩ := rows_K hk.row
  have small {b} (hb : b < B) : b < 2 ^ 16 := by nlinarith
  have ff : below g (front K.φ pub.1 (.inr (.send i S (.commit m))) t) c = (carried K.φ t i S id B (.commit m)).elim (.pure ((none, t), c))
      fun y => (below g (stepAt i 0 (.inr y)) c).map fun r => ((r.1.bind (spoken K.φ), t), r.2) := by
    unfold front
    simp only [if_neg (not_not.2 hi), ep]
    cases carried K.φ t i S id B _
    · rfl
    · exact (below_bind ..).trans (congrArg _ (funext fun a => by simp; rfl))
  rcases ec : carried K.φ t i S id B (.commit m) with _ | y
  · refine couple_pure (none, placed s i S (s.signers i S), t, c) (no fun p hp ⟨b, h1, hb, h3, _⟩ => ?_) (by rw [ff, ec]; rfl) (h.same i S [])
    rw [hp] at z
    refine anyOf_none (Option.map_eq_none_iff.1 ec) (.commit id b) ⟨?_, rfl, by rw [← a7, ← z.named.2.2.2]; exact hb, fun a => ?_⟩
    · show m = _
      rw [commit_request h1, z.named.1]
    · rw [z.retired b a] at h3; cases h3
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 ec
  replace hy := anyOf_some hy
  cases y <;> try exact hy.1.elim
  rename_i id' b
  obtain ⟨hm, rfl, hb, nr⟩ := hy
  replace hm : m = str id' ++ two b := hm
  have parse {p : Pool} (L : Live g i S t (c.state i) id' h' r mm p) : Parse.all (do pure (← Parse.take 32, ← Parse.num 2)) m = .ok (p.id, b) := by
    have := Honest.head_app (f := fun id b => pure (id, b)) (s := []) (str_length id') (small hb) rfl
    rwa [hm, L.named.1, ← List.append_nil (str id' ++ two b)]
  rw [ff, ec, Option.elim_some, below_step g c h.corrupt i hi.1 0 (.inr (.commit id' b, fun _ => none)) trivial
    (fun a => (Bool.false_ne_true a).elim) Bool.false_ne_true]
  simp only [Sum.map_inr, step₂_commit, ev₂_map, ev₂_inner, Glaze.Game.control, a1]
  by_cases ok : h'.tag ≠ none ∧ b < h'.blocks ∧ h'.stage b = .fresh
  swap
  · simp only [if_neg ok, ev₀_pure, PMF.pure_map, PMF.bind_const]
    refine couple_pure (none, placed s i S (s.signers i S), t, stepped c i 0 (.inr (.commit id' b, fun _ => none)) (.inner .refused, none)
      (c.state i) c.shared) (no fun p hp ⟨b', h1, hb', h3, ht⟩ => ok ?_) rfl
      (h.onPool hi ep Bool.false_ne_true (.inl Bool.false_ne_true) (.refl ..) (.refl ..) rfl (h.signers i S hi).1 P₀)
    rw [hp] at z
    cases (parse z).symm.trans h1
    have sg := z.stages b hb'
    rw [h3] at sg
    refine ⟨fun e => ?_, a7 ▸ hb, ?_⟩
    · have := z.tag.1
      rw [e] at this
      obtain ⟨_, a⟩ := Option.isSome_iff_exists.1 ht
      rw [a] at this; cases this
    · cases hst : h'.stage b <;> rw [hst] at sg <;> first | rfl | exact sg.elim
  rcases hp : (s.signers i S).pool with _ | p <;> rw [hp] at z
  · exact (ok.1 z.2.1).elim
  have hb' : b < p.blocks := by rw [z.named.2.2.2, a7]; exact hb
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
  set k := st.1.1.1.1
  set xr := Y.Δ.rest st.1.1.1.2.2.key S i
  let W (n : ℕ) : Twist .spec := g (.inl (.inr (.inl (.inr (.tossOut r.seed i (b * Y.ρ.K + n))))))
  let q' (n : ℕ) : Option ((Entry × (Fin 257 → ℤ)) × Twist .spec) := (st.2.listed (id', b * Y.ρ.K + n)).map (·, W n)
  let qs (n : Fin Y.ρ.K) := q' n
  have law := law_committed (ρ := Y.ρ) ⟨_, hk.row, rfl⟩ Y.shape k.1.2 xr qs
  let sh (n : ℕ) := Sample.shell p.fixed[b * Y.ρ.K + n]!.j p.fixed[b * Y.ρ.K + n]!.j' ((W n).shift.val, (W n).shift'.val)
  let dr (v : B32 × (Fin Y.ρ.K → Option ((ℤ × ℤ × (Fin 257 → ℤ)) × Pair))) : List (Latent × Nonce) :=
    .ofFn fun n => back k (sh n) ((v.2 n).getD default)
  let cm (sd : B32) : Dig := g (.inl (.inr (.inl (.inl (.padCommit id' i b sd)))))
  let xs (v : B32 × (Fin Y.ρ.K → Option ((ℤ × ℤ × (Fin 257 → ℤ)) × Pair))) : Glaze.Game.Block Y.G (Pad 10) := fun n =>
    (v.2 n).elim 0 fun x => JointTest.cells (Common.image k.1.2 x.2) + g (.inl (.inr (.inl (.inl (.cellPad id' i b v.1 n)))))
  let σ' (v) : Signer := { s.signers i S with pool := some (p.put b (.committed (dr v) (str v.1) (str (cm v.1)))) }
  have key (seed : B32) (f v j) (e : committed Y.ρ Y.shape k.1.2 xr qs (glue (g (.inr (.commit seed (id', i, b)))) f) 0 = some (v, j)) :
      T seed f = some (.ok (str (cm v.1) ++ padded (xs v)), σ' v) ∧
      ∀ n, ∃ y, v.2 n = some y ∧ y.1.1 = (y.1.2.1 + 2 ^ 53) / 2 ^ 54 ∧ 0 ≤ y.1.2.1 ∧ y.1.2.1 < 2 ^ 69 := by
    have ef : stream (O f).H "glaze/commit" [str seed, p.id, two κ.id, two b] = glue (g (.inr (.commit seed (id', i, b)))) f := by
      rw [X.gives (.inr (.commit seed (id', i, b))) (small hb), z.named.1]
      funext n
      unfold glue
      split
      · exact (if_neg (by omega)).trans (congrArg _ (Nat.zero_add n).symm)
      · exact if_pos ⟨rfl, by omega⟩
    generalize glue (g (.inr (.commit seed (id', i, b)))) f = F at e ef
    replace e := Option.map_eq_some_iff.1 e
    obtain ⟨⟨L, j'⟩, e, ev⟩ := e
    obtain ⟨rfl, -⟩ := Prod.mk.inj ev
    rw [show List.ofFn qs = (List.range Y.ρ.K).map q' from List.ext_getElem (by simp) fun n _ _ => by simp only [qs, List.getElem_ofFn, List.getElem_map, List.getElem_range],
      List.foldlM_map] at e
    obtain ⟨f1, f2, f3⟩ := fold_map (T := fun n a => (q' n).elim (some (none, a)) fun y =>
      (sampler Y.ρ Y.shape k.1.2 xr y.1 y.2 F a).map fun z => (some z.1, z.2)) (T' := fun n a => p.attempt (O f) κ tt.seed F (b * Y.ρ.K + n) a) (fun n y => back k (sh n) (y.getD default))
      (fun _ y => ∃ x, y = some x ∧ x.1.1 = (x.1.2.1 + 2 ^ 53) / 2 ^ 54 ∧ 0 ≤ x.1.2.1 ∧ x.1.2.1 < 2 ^ 69) (fun n hn a y ey => by
        obtain ⟨-, -, e', d', l1, l2, -, -, l3, -⟩ := sg.2 n hn
        obtain ⟨s1, rot, s2, s3, -⟩ := X.gives (.inl (.inr (.inl (.inr (.tossOut r.seed i (b * Y.ρ.K + n)))))) (by nlinarith)
        have hA : SameMatrix (.ofFn fun a => .ofFn fun b => Fips204.ntt (.ofFn (k.1.2 a b))) k := same_ntt k.1.2
        replace ey : (sampler Y.ρ Y.shape k.1.2 xr (e', d') (W n) F a).map (fun z => (some z.1, z.2)) = some y := by
          rw [show q' n = some ((e', d'), W n) from congrArg (Option.map _) l1] at ey; exact ey
        have se := sampler_eq (σ := Y.shape) (e := e') (a := d') (w := W n) (Play.holding Y.ρ xr (Y.shape xr e'.κ).1 (Y.shape xr e'.κ).2) rfl hA s3
          (fixed := p.fixed[b * Y.ρ.K + n]!) (by rw [l3]) (by rw [l3]) (by rw [l3]) F a
        replace ey := Option.map_eq_some_iff.1 (((congrArg _ se).trans (Option.map_map ..)).symm.trans ey)
        obtain ⟨w, ew, rfl⟩ := ey
        obtain ⟨c1, c2⟩ := committing_back (a := d') hA s3 (by rw [l3]) ew
        refine ⟨?_, _, rfl, rfl, c2⟩
        have sf : shifts (O f).H tt.seed κ.id (b * Y.ρ.K + n) = ((W n).shift.val, (W n).shift'.val) := by
          rw [shifts, stream_other _ _ _ _ _ (by decide), ← seedE]; exact s1.symm
        have ex : (O f).expand tt.seed κ.id (b * Y.ρ.K + n) = some rot := by rw [← seedE]; exact s2
        rw [Pool.attempt, ex, sf]
        simp only [Function.comp, Option.getD_some, sh, ← c1]
        rw [← ew, l2]
        simp only [O, programsFor, committing, kk.1.trans kk.2.1.symm, ← kk.2.2.1, Option.bind_eq_bind, Option.bind_some, polys]
        generalize Nonce.build _ _ _ _ _ _ = o
        cases o <;> rfl) e
    have gd (n : Fin Y.ρ.K) : L.getD n none = L[n.val]! := by rw [List.getD_eq_getElem?_getD, List.getElem!_eq_getElem?_getD]; rfl
    refine ⟨?_, fun n => by simpa only [gd] using f3 n n.isLt⟩
    have ed : ((List.range Y.ρ.K).map fun n => back k (sh n) (L[n]!.getD default)) = dr (string 32 F 0, fun n => L.getD n none) :=
      List.ext_getElem (by simp [dr]) fun n _ _ => by simp only [dr, gd, List.getElem_map, List.getElem_range, List.getElem_ofFn]
    have es : read F 0 32 = str (string 32 F 0) := rfl
    have ec : padCommit (O f).H p.id κ.id b (str (string 32 F 0)) = str (cm (string 32 F 0)) := by
      rw [padCommit, digest, stream_other _ _ _ _ _ (by decide), z.named.1]
      exact (X.gives (.inl (.inr (.inl (.inl (.padCommit id' i b _))))) (small hb)).symm
    rw [ed] at f1
    simp only [T, Signer.onPool, hp, Pool.commit, parse z, Honest.lift_bind, Pool.names, Honest.need_true (⟨trivial, hb'⟩ : _ ∧ _), hs, ht,
      orElse, Option.elim, ef, es, ec]
    refine congrArg (Option.map _) (show Run.keep p _ = some (_, _) from ?_)
    unfold Run.keep
    refine (congrArg (Option.map _) (History.run_bind.2 ⟨(_, _), run_option.2 f1, rfl⟩)).trans
      (congrArg some (Prod.ext (congrArg Except.ok (congrArg (str (cm (string 32 F 0)) ++ ·) ?_)) rfl))
    rw [padded_eq, ← (Honest.pack_flatMap 10 Y.G.ρ.K (rowOf _) (rowOf_ok _)).1]
    refine List.flatMap_congr fun n hn => congrArg _ ?_
    have hn : n < Y.ρ.K := List.mem_range.1 hn
    obtain ⟨y, ey, -⟩ := f3 n hn
    have cp : padList _ = cellPad (K.X g 0).H (str id') i b (str (string 32 F 0)) n 1536 10 :=
      X.gives (.inl (.inr (.inl (.inl (.cellPad id' i b _ ⟨n, hn⟩))))) (small hb)
    rw [rowOf, dif_pos hn, cellPad, stream_other _ _ _ _ _ (by decide), ← cellPad, z.named.1]
    simp only [xs, dr, gd, at_ofFn _ ⟨n, hn⟩, ey, Option.elim_some, Option.getD_some, back, ← padList_add, cp]
    rfl
  rw [hh, PMF.map_bind]
  refine couple_bind _ fun seed _ => ?_
  let st' (v : B32 × (Fin Y.ρ.K → Option ((ℤ × ℤ × (Fin 257 → ℤ)) × Pair))) : Y.S.State :=
    ((((k, st.1.1.1.2.1.staged id' h' b (.committed (cm v.1)), { st.1.1.1.2.2 with seed := update st.1.1.1.2.2.seed (id', b) v.1 }), st.1.1.2), st.1.2),
      { st.2 with drawn := fun x => if h : ∃ n : Fin Y.ρ.K, x = (id', Glaze.Game.number (Γ := Y.G) b n) then v.2 h.choose else st.2.drawn x })
  refine ⟨(beyond (committed Y.ρ Y.shape k.1.2 xr qs) (g (.inr (.commit seed (id', i, b))))).map fun v =>
    (some (str (cm v.1) ++ padded (xs v)), placed s i S (σ' v), t, stepped c i 0 (.inr (.commit id' b, fun _ => none))
      (.inner (.commit (cm v.1) (xs v)), none) (st' v) c.shared), ?_, ?_, fun a ha => ?_⟩
  · rw [overTail_map law _ fun f v j e => (key seed f v j e).1, PMF.map_comp, PMF.map_comp]; rfl
  · rw [if_pos ok, ev₀_bind, a5, ev₀_commit _ _ _ _ _ _ _ a2 rfl, PMF.bind_map]
    simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, ev₀_pure, PMF.pure_map]
    rfl
  · obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ha
    obtain ⟨f, j, e⟩ := beyond_mem law hv
    refine h.onPool hi ep Bool.false_ne_true (.inl Bool.false_ne_true) ⟨⟨rfl, rfl, rfl⟩, fun x a => ⟨update_of_ne a .., rfl, rfl, rfl, fun n =>
      ⟨update_of_ne (fun e => a (Prod.mk.inj e).1) .., rfl, dif_neg fun ⟨_, e⟩ => a (Prod.mk.inj e).1⟩⟩⟩ (.refl ..) rfl (h.signers i S hi).1 ?_
    rw [Pooled, ep]
    refine ⟨_, r, mm, update_self .., a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, z.put hb' (by rw [ht]; rfl) nr rfl rfl rfl
      (fun b' a => update_of_ne (by simpa using a) ..) (fun b' a n hn => dif_neg fun ⟨_, e⟩ => number_ne (G := Y.G) a.symm hn (Prod.mk.inj e).2)
      ⟨sg, fun n hn => ?_, rfl, congrArg _ (update_self ..)⟩⟩
    have ex : ∃ n' : Fin Y.ρ.K, (id', b * Y.ρ.K + n) = (id', Glaze.Game.number (Γ := Y.G) b n') := ⟨⟨n, hn⟩, rfl⟩
    have ch : ex.choose = ⟨n, hn⟩ := Fin.ext (Nat.add_left_cancel (Prod.mk.inj ex.choose_spec).2).symm
    obtain ⟨y, ey, y1, y2⟩ := (key seed f v j e).2 ⟨n, hn⟩
    have dn : (dr v)[n]! = back k (sh n) y := by simp only [dr, at_ofFn _ ⟨n, hn⟩, ey, Option.getD_some]
    rw [dn]
    refine ⟨(dif_pos ex).trans ?_, List.length_ofFn, y2⟩
    have fo : fn (List.ofFn y.1.2.2) = y.1.2.2 := funext (get_ofFn _)
    simp only [ch, ey, back, fo, pairOf_polys, ← y1]
    rfl

end Refine.Glaze.Play
