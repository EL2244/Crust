import Potluck.BlackBox.V3Run
/-! A strong forgery in game G₂ is a strong forgery for FAEST[32 + e]. -/
namespace Faest.BlackBox.V3
open Prog hiding pure bind
open Single (SignerQ SignerSig play serve viaRO)
open Single.Detach (Det)
variable {C : Ctx} {α β : Type} {N e w : Nat} {A : C.PreForger} {H H₀ : Hash C.P.M} {k : C.Key} {pk : PK C.P}

def Fits (H : Hash C.P.M) (l : Log C N) : Prop := ∀ q a, Event.ro q a ∈ l → H q = a

def wideJudge (e : Nat) (pk : PK C.P) (r : (Bits × Bits × BitVec e) × Issued) : Prog C.O Bool :=
  (renamed (widen r.1.2.2) (C.verifyBits pk r.1.1 r.1.2.1)).bind fun ok => .pure (ok && !(r.1.2.2 == 0#e && r.2.contains (r.1.1, some r.1.2.1)))

theorem wideJudge_ok {hi : BitVec e} {H' msg σ} {s : Issued} (l : Like (wideH pk H hi) H') (d : dig (wideH pk H hi) pk msg = ev H' (C.label pk))
    (sh : Shaped σ) (h : (wideH pk H hi (narrow (stemAt H' pk σ) σ.ctr)).setWidth _ = σ.ch3) (fr : hi = 0#e → (msg, some σ.toBits) ∉ s) :
    val (own pk H) (wideJudge e pk ((msg, σ.toBits, hi), s)) yes = 1 := by
  rw [wideJudge, val_bind, val_renamed]
  refine (val_verify l d sh _).trans ?_
  rw [h, val_pure]
  exact ind_true (by simpa [Decidable.imp_iff_not_or] using fr)

theorem last_congr {H' : Hash C.P.M} (h : ∀ q, Fixed q → H' q = H q) (mu σ) : last H' pk mu σ = last H pk mu σ := by
  rw [last, last, ev_congr (fixed_rebuild ..) h]

theorem stemAt_ctr (σ : Signature C.P) (c) : stemAt H pk { σ with ctr := c } = stemAt H pk σ := by
  have : rebuild C pk { σ with ctr := c } = rebuild C pk σ := by simp only [rebuild]
  rw [stemAt, stemAt, this]

/-- The interval that holds the verifier's last query. -/
noncomputable def window (e m : Nat) (H₀ : Hash C.P.M) (pk : PK C.P) (r : Out C N) : Fin (m + 1) :=
  let mu : C.Mu := (Classical.epsilon fun a => Event.ro ⟨.H20, C.z0 pk r.1.msg⟩ a ∈ r.2.2).setWidth _
  Fin.ofNat _ (rank C r.2.2 (last H₀ pk mu (mask C mu r.1.σ)) / 2 ^ (31 + e))

theorem forge_ok (hC : C.OK) (hk : C.validKey pk k = true) (hf : Finds e pk H) (h0 : ∀ q, Fixed q → H₀ q = H q) {m}
    {P : Fin N → C.Presig} {σ : Fin N → Signature C.P} {s : Issued} {o : Single.Outcome C} {n l}
    (hσ : ∀ j, stemAt H pk (σ j) = stem C (P j) ∧ (σ j).ctr.toNat < 2 ^ 31) (hs : ∀ z ∈ s, ∃ j, z = ([], some (σ j).toBits))
    (fine : Fine P l) (hw : Wins k o) (win : w = (window e m H₀ pk (o, n, l)).val)
    (hb : Booked (fun j mu => ((P j).a, some (mask C mu (σ j)))) pk o.signed l) (hd : ∃ a, Event.ro ⟨.H20, C.z0 pk o.msg⟩ a ∈ l)
    (ho : ∀ H', Fits H' l → o.won = (ev H' (C.verify' pk o.msg o.σ) && C.isFresh true o.signed o.msg o.σ.toBits))
    (fits : Fits (fun q => H (route C e w (plain P) l q)) l) (len : ∀ st, (tried C st l).length ≤ (m + 1) * 2 ^ (31 + e)) :
    val (own pk H) (forge C e pk (result e w H pk P (o, n, l))) (fun a => val (own pk H) (wideJudge e pk (a, s)) yes) = 1 := by
  simp only [forge, result]
  cases hg : o.guesses.find? (C.validKey pk) with
  | some k' =>
    dsimp only
    generalize hm : toBits 0#8 = msg
    have lk := like_withLabel (H := wideH pk H 0#e) (dig (wideH pk H 0#e) pk msg)
    have d := (ev_withLabel (H := wideH pk H 0#e) (dig (wideH pk H 0#e) pk msg) pk).symm
    generalize withLabel C _ _ = H' at lk d
    rw [val_bind, val_renamed, show (fun q => own pk H (widen 0#e q)) = wideH pk H 0#e from rfl, val_sign lk d]
    generalize seedsOf _ = x
    obtain ⟨y, hy⟩ := hf H' (lk.symm.trans (like_wide _)) k' x
    obtain ⟨-, y1, y2, -⟩ := short_some hy fun _ => rfl
    obtain ⟨r1, r2⟩ := rebuild_bare hC (List.find?_some hg) (p := presigOf H' k' pk x) rfl y1
    rw [signWith_eq hy, val_pure, orZero, Option.getD_some]
    generalize presigOf H' k' pk x = p at *
    refine wideJudge_ok lk d r1 (by rw [wide_low, stemAt, r2]; exact y2) fun _ mem => ?_
    obtain ⟨j, x⟩ := hs _ mem
    exact absurd (hm.trans (Prod.mk.inj x).1) (by decide)
  | none =>
    replace hw : o.won = true := hw.resolve_right fun h => List.find?_eq_none.1 hg k h hk
    have ans {x a} (h : Event.ro ⟨.H20, x⟩ a ∈ l) : H ⟨.H20, x⟩ = a := fits _ _ h
    simp only [window] at win
    rw [← ans (Classical.epsilon_spec hd), ← dig, last_congr h0] at win
    have acc (H' : Hash C.P.M) (f : Fits H' l) (same : ∀ q : Query, q.tag ≠ .H23 → q.tag ≠ .H3 → H' q = H q) :
        (Shaped o.σ ∧ (H' (last H pk (dig H pk o.msg) (mask C (dig H pk o.msg) o.σ))).setWidth _ = o.σ.ch3) ∧
          ∀ x, (o.msg, x) ∈ o.signed → true = true ∧ x ≠ some o.σ := by
      have d : dig H' pk o.msg = dig H pk o.msg := congrArg _ (same ⟨.H20, _⟩ nofun nofun)
      rwa [ho H' f, Bool.and_eq_true, isFresh_iff, ev_verify, d, last_congr (H := H) fun q (h : _ = _) =>
        same q (fun e => by rw [e] at h; cases h) fun e => by rw [e] at h; cases h] at hw
    generalize hτ : mask C (dig H pk o.msg) o.σ = τ at win acc ⊢
    have q1 : stemOf C (last H pk (dig H pk o.msg) τ) = stemAt H pk τ := by rw [last, stemOf_point, stemAt]
    have q2 : fieldCtr C (last H pk (dig H pk o.msg) τ) = τ.ctr := by rw [last, fieldCtr_point]
    have q3 : (last H pk (dig H pk o.msg) τ).tag = .H23 := by rw [last, point]
    have q4 {a b mu c} (h : last H pk (dig H pk o.msg) τ = point C a b mu c) : dig H pk o.msg = mu := by
      rw [last] at h; exact (point_inj h).2.2.1
    generalize last H pk _ τ = Q at win acc q1 q2 q3 q4 ⊢
    obtain ⟨⟨v1, v2⟩, fr⟩ := acc _ fits fun q a b => congrArg H (route_other _ _ a b)
    have logged : Q ∈ asked l := Classical.byContradiction fun no => by
      have t (a : C.Ans) := (acc (fun q => if q = Q then a else H (route C e w (plain P) l q))
        (fun q b h => (ite_eq_right (by rintro rfl; exact no (mem_asked h))).trans (fits q b h))
        fun q a b => (ite_eq_right (by rintro rfl; exact a q3)).trans (congrArg H (route_other _ _ a b))).1.2
      have x := congrArg (·.getLsbD 0) ((t 0).trans (t (.allOnes _)).symm)
      have := hC.params.lam_ge
      simp [Params.M] at x; omega
    rw [Fin.val_ofNat, Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2
      (Nat.lt_of_lt_of_le (show rank C l Q < _ from List.idxOf_lt_length_of_mem (self_tried q3 logged)) (len _)))] at win
    obtain ⟨c, hc⟩ : ∃ c, counter C e w (plain P) l Q = some c := by
      rw [counter, ite_eq_left win.symm]; split <;> exact ⟨_, rfl⟩
    simp only [route, q3, ite_true, hc, Option.elim, q1] at v2
    simp only [hc, Option.getD_some, val_pure]
    have τ3 : τ.ch3 = o.σ.ch3 := by rw [← hτ]; rfl
    refine wideJudge_ok (like_wide _) (dig_wide _) (by rw [← hτ]; exact v1) (by rw [stemAt_ctr, wide_narrow]; exact v2.trans τ3.symm) fun hi mem => ?_
    obtain ⟨i, x⟩ := hs _ mem
    replace x := congrArg (Signature.read C.P) (Option.some.inj (Prod.mk.inj x).2)
    rw [Signature.read_toBits, Signature.read_toBits] at x
    obtain ⟨lt, ⟨wr, rfl⟩ | ⟨-, big, -⟩⟩ := counter_some hc
    · obtain rfl : τ = σ i := by rw [← x, q2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      obtain ⟨j, mu, f, pt, st⟩ := wr.elim
      obtain rfl := fine.1 i j (by rw [← (hσ i).1, ← q1, st])
      obtain ⟨msg, a, b1, b2, b3⟩ := hb _ f
      obtain ⟨a', hd⟩ := hd
      obtain rfl : msg = o.msg := Classical.byContradiction fun ne =>
        fine.2.2 ⟨_, _, _, _, b1, hd, fun e => ne (Ctx.z0_inj e).2, by rw [b2, ← ans hd]; exact (q4 pt).symm⟩
      exact (fr _ b3).2 (by dsimp only; rw [← q4 pt, ← hτ, mask_mask])
    · have a := (hσ i).2
      have b := congrArg BitVec.toNat hi
      rw [high_toNat lt, BitVec.toNat_zero] at b
      rw [← x] at a
      simp only [BitVec.toNat_ofNat] at a
      have := half_ge e
      omega

variable [NeZero N]

theorem via_any (pub ro fin) {P} {p : Prog C.O α} (hp : Det P p) (n) (l : Log C N) :
    ∃ x l', (viaRO C p).simulate (purePool pub ro fin) (n, l) = .pure (x, n, l') ∧ l ⊆ l' ∧ fins l' = fins l ∧
      (∀ H, Fits H l' → x = ev H p) ∧ ∀ q k, p = .query q k → ∃ a, Event.ro q a ∈ l' := by
  induction p generalizing l with
  | pure a => exact ⟨a, l, rfl, fun _ => id, rfl, fun _ _ => rfl, fun _ _ h => nomatch h⟩
  | unif n k _ => exact False.elim hp
  | query q k ih =>
    obtain ⟨x, l', h1, h2, h3, h4, -⟩ := ih (ro l q) (hp.2 _) (.ro q (ro l q) :: l)
    exact ⟨x, l', h1, fun _ h => h2 (List.mem_cons_of_mem _ h), h3, fun H f => by rw [ev, f _ _ (h2 List.mem_cons_self)]; exact h4 H f,
      fun _ _ e => by cases e; exact ⟨_, h2 List.mem_cons_self⟩⟩

theorem play_any (pub ro fin) :
    All (fun r : Out C N => Booked fin pk r.1.signed r.2.2 ∧ (∃ a, Event.ro ⟨.H20, C.z0 pk r.1.msg⟩ a ∈ r.2.2) ∧
        ∀ H, Fits H r.2.2 → r.1.won = (ev H (C.verify' pk r.1.msg r.1.σ) && C.isFresh true r.1.signed r.1.msg r.1.σ.toBits))
      ((play C (Fin N) true A pk).simulate (purePool pub ro fin) (0, [])) := by
  simp only [play, bind_eq, pure_eq, simulate_bind, simulate_pure]
  refine (all_nested (S := C.PreSig) (h := serve C pk) (g := purePool pub ro fin)
    (I := fun b s => Booked fin pk b.signed s.2 ∧ Linear b.presigs s.1 ((fins s.2).map (·.1)))
    (serve_inv pk) (A pk) (s := {}) (t := (0, [])) ⟨fun _ h => (nomatch h), fun _ _ => Nat.zero_le _⟩).bind ?_
  rintro ⟨⟨x, b⟩, n, l⟩ ⟨h1, -⟩
  dsimp only at h1 ⊢
  generalize Signature.read C.P x.2 = σ
  obtain ⟨y, l', e, e1, e2, e3, e4⟩ := via_any pub ro fin (Single.Detach.det_verify pk x.1 σ) n l
  rw [e, pure_bind', all_pure]
  dsimp only
  exact ⟨h1.mono (fun _ => id) e1 e2, e4 _ _ rfl, fun H f => by rw [← e3 H f]⟩

theorem game2_fits (P : Fin N → C.Presig) (σ) :
    All (fun r : Out C N => Ok P r.2.2 → Fits (fun q => H (route C e w (plain P) r.2.2 q)) r.2.2) (game2 e w H A pk P σ) := by
  have old {x l q a} (h : Ok P l → Fits (fun q => H (route C e w (plain P) l q)) l) (ok : Ok P (x :: l)) (m : Event.ro q a ∈ l) :
      H (route C e w (plain P) (x :: l) q) = a := by rw [(stable ok (.inl (mem_asked m))).2]; exact h ok.tail q a m
  refine all_simulate (I := fun s : Nat × Log C N => Ok P s.2 → Fits (fun q => H (route C e w (plain P) s.2 q)) s.2)
    (fun x s h => ?_) _ fun _ _ _ h => absurd h List.not_mem_nil
  cases x with
  | pre => exact h
  | ro x => exact fun ok q a m => (List.mem_cons.1 m).elim (fun e => by cases e; exact congrArg H (route_ro (.inl rfl))) (old h ok)
  | fin j mu => exact fun ok q a m => (List.mem_cons.1 m).elim (fun e => by cases e) (old h ok)

theorem all_every {S : Sig} {p : Prog S α} {Q : β → α → Prop} (h : ∀ b, All (Q b) p) : All (fun a => ∀ b, Q b a) p := by
  induction p with
  | pure a => exact h
  | unif n k ih => exact fun i => ih i fun b => h b i
  | query q k ih => exact fun i => ih i fun b => h b i

theorem atMost_or {S : Sig} {p : Prog S α} {a b c : S.Q → Bool} {n m} (h : ∀ q, c q → a q ∨ b q) (ha : AtMost a p n) (hb : AtMost b p m) :
    AtMost c p (n + m) := by
  induction p generalizing n m with
  | pure a => trivial
  | unif j k ih => exact fun i => ih i (ha i) (hb i)
  | query q k ih =>
    have ⟨a1, a2⟩ := atMost_query.1 ha
    have ⟨b1, b2⟩ := atMost_query.1 hb
    have := h q
    refine atMost_query.2 ⟨?_, fun r => (ih r (a2 r) (b2 r)).mono ?_⟩ <;> clear ih a2 b2 ha hb h <;> grind

theorem game2_tried {q m} (hA : C.PreBounded A q N 0) (hm : ∀ st, (A pk).AtMost (asksStem C st) m) (P : Fin N → C.Presig) (σ) :
    All (fun r : Out C N => ∀ st, (tried C st r.2.2).length ≤ m + 1) (game2 e w H A pk P σ) := all_every fun st => by
  let p' : SignerQ C (Fin N) → Bool := fun | .ro q => hasStem C st q | _ => false
  have sub {α} {p : Prog C.O α} {n} (h : AtMost (S := C.O) (Ctx.hasTag .H23) p n) : AtMost (S := C.O) (hasStem C st) p n :=
    atMost_or (m := 0) (fun _ h => .inl (decide_eq_true (of_decide_eq_true h).1)) h (Single.Count.never _)
  have := Single.Count.played (P := hasStem C st) (p' := p') (p₁ := asksStem C st) (pk := pk) (fun _ => rfl) 0 0 0
    (fun _ => sub (Ctx.atMost_hash .H20 ..)) rfl (fun _ _ => rfl) (fun _ _ => sub (Single.Count.verify pk _ _)) (fun _ => rfl) (hm st) hA true
  refine (all_measure (fun s : Nat × Log C N => (tried C st s.2).length) (fun x s => ?_) this (0, [])).mono fun r h => ?_
  · cases x with
    | ro x =>
      show (if hasStem C st x then tried C st s.2 ++ [x] else tried C st s.2).length ≤ _ + if hasStem C st x then 1 else 0
      split <;> simp
    | _ => exact Nat.le_refl _
  · simpa [tried, Single.Count.costVerify, Ctx.costRec, Ctx.tg] using h

end Faest.BlackBox.V3
