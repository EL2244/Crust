-- Counterpart under static corruption: `MoulinMajority.Counted.Proof.Programs.WireAudit`.
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.Code.WirePut
namespace MoulinMajority.Adaptive.OnBytes.Code
export MoulinMajority.Adaptive.Code (asKey ncode ev_nonce nonce_key spine_of ridOn after_k after_new new_of_packed sparse)
export MoulinMajority.Counted.Programs (picked)
end MoulinMajority.Adaptive.OnBytes.Code
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 20000
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedVariables false
namespace MoulinMajority.Adaptive.OnBytes.Code.Wire
attribute [local instance] Bad.none
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
variable {G : Setup} {k : Kit G} {E : Library} {v w : Val} {c c' c'' : Code} {a b i j m m' m'' β π : ℕ} {l : Link G} {s : Wires G}

abbrev Look (G : Setup) := List Step × List (Party G × KeyInfo)
def atOf (l : Link G) (before now : Look G) : ℕ ⊕ ℕ := if before.1.length < now.1.length then .inr before.1.length else l.runBelow
def noted (l : Link G) (now : Look G) (s : Wires G) : Wires G :=
  now.2.head?.elim s fun y => { s with stored := (l.party, l.digest, y.2, l.keys) :: s.stored }
def turns (l : Link G) (before now : Look G) : Prop := before.1.length < now.1.length ∧ ¬ l.task.slots = 0
instance {y z : Look G} [h : Ev E v (y.1.length < z.1.length ∧ ¬ l.task.slots = 0) (sized a) c m] : Ev E v (turns l y z) (sized a) c m := h
def turned (l : Link G) (P : Prop) (a : ℕ ⊕ ℕ) (p q : ℕ) (y : Bytes) : Link G :=
  { l with task := if P then l.task.afterCommit else l.task, n := if P then 17 else l.n, runBelow := a, live := p, taken := q, picks := y }
theorem Sane.turn (h : Sane l) (n0 : l.n ≠ 0) (y z : Look G) (p q : ℕ) (x : Bytes) : Sane (turned l (turns l y z) (atOf l y z) p q x) := by
  unfold Sane turned atOf; dsimp only
  by_cases P : turns l y z
  · simp only [if_pos P, if_pos P.1]; exact ⟨.inr ⟨rfl, (after_new _).trans (new_of_packed P.2)⟩, nofun, fun _ => after_k _⟩
  simp only [if_neg P]; split_ifs with e
  · exact ⟨h.1.imp_right fun u => ⟨rfl, u.2⟩, fun u => (n0 u).elim, fun _ => not_not.1 fun g => P ⟨e, g⟩⟩
  · exact ⟨h.1, fun u => (n0 u).elim, h.2.2⟩
def stepped (l : Link G) (i : ℕ) (r : Broadcast G) (p : Private G) : W G Bytes :=
  down .look >>= fun before => down (.step l r p) >>= fun said => down .look >>= fun now =>
  (if before.2.length < now.2.length then modify (noted l now) else pure ()) >>= fun _ =>
  (turned l (turns l before now) (atOf l before now) (liveOf l (atOf l before now) now)
    (takenOf l.task r.list (liveOf l (atOf l before now) now)) (picksOf (atOf l before now) now)).put i said
theorem core_turned (h : l.rid ≠ none) (P : Prop) (a : ℕ ⊕ ℕ) (p q : ℕ) (y : Bytes) : core l = core (turned l P a p q y) := by
  obtain ⟨I, e⟩ := Option.ne_none_iff_exists'.1 h; simp only [core, origin, turned, e, Option.elim]
def marked (t : Task G) (l : Link G) (x : Cut G) (r : Broadcast G) (wide : Option ℕ) : Link G :=
  { l with ditherSalt := if l.n = 2 then x.word else l.ditherSalt, audited := if l.n = 3 then r.audited else l.audited
           rid := if l.n = 1 then some (ridOn t r) else l.rid, wide := wide }
theorem core_marked (h : l.n = 1 ↔ l.rid = none) (x r wide) : core l = core (marked l.task l x r wide) := by
  simp only [core, origin, marked]; split_ifs with e; exacts [by rw [h.1 e]; rfl, rfl]
def seeding (k : Kit G) (t : Task G) (l : Link G) : W G (Option ℕ) :=
  if l.n = 23 ∧ t.cap.1 = 0 then down (.sec (.source (k.host l.party))) >>= fun _ => some <$> down (.sec .seed) else pure l.wide
def audits (k : Kit G) (t : Task G) (l : Link G) (i : ℕ) (x : Cut G) (s : Wires G) (y rid : Bytes) (bad : Finset (Party G)) : W G Bytes :=
  (if l.n = 3 ∧ ¬ t.attempts = 0 then down (.sec (.ask (.g (label "audit") (encode [rid, x.word])))) else pure 0) >>= fun a =>
  (fun r => seeding k t l >>= fun o => stepped (marked t l x r o) i r ⟨fun _ => none, (marked t l x r o).received x, bad⟩) (l.common x s a y)
def own (l : Link G) (x : Cut G) : W G Unit := (x.listed l.party).elim (pure ()) fun y => l.entry l.last y.1 >>= fun e => need' (y.2 = e) >>= fun _ => pure ()
def taking (k : Kit G) (l : Link G) (i : ℕ) (x : Cut G) (s : Wires G) (y : Bytes) : W G Bytes :=
  own l x >>= fun _ => l.spoiled x >>= fun bad =>
  (if l.n = 0 then Hash "rid" (l.parts ++ (seats l.task).map fun j => x.bytes j) else pure l.sid) >>= fun rid =>
  Hash "view" [if l.n = 0 then rid else l.digest, y] >>= fun dg =>
  (fun l₁ : Link G => (if l₁.n = 1 then l₁.keyed k x s else pure l₁) >>= fun l₂ => audits k l.task l₂ i x s y rid bad) { l with sid := rid, n := l.n + 1, digest := dg }
theorem noted_eq (now : Look G) : (fun s : Wires G => { s with stored := (now.2.take 1).map (fun y => (l.party, l.digest, y.2, l.keys)) ++ s.stored }) = noted l now := by
  funext s; unfold noted; cases now.2 <;> rfl
theorem live_eq (a : ℕ ⊕ ℕ) (now : Look G) : (match a.getRight?.bind (now.1[·]?) with
    | some (.testValue y) => (List.range 32).countP (y · ≠ none) | _ => l.live) = liveOf l a now := by
  unfold liveOf; rcases a.getRight?.bind _ with _ | x
  · rfl
  · cases x <;> rfl
theorem picks_eq (a : ℕ ⊕ ℕ) (now : Look G) : (match a.getRight?.bind (now.1[·]?) with
    | some (.testValue y) => (List.range 32).flatMap fun τ => (y τ).elim [] fun c => List.ofFn fun e => Fin.ofNat 256 (c e % 3).toNat | _ => []) =
    picksOf a now := by
  unfold picksOf; rcases a.getRight?.bind _ with _ | x
  · rfl
  · cases x <;> rfl
abbrev replyCost : Poly := ⟨31 * 2 ^ 43, 63 * 2 ^ 10, 0, 21 * 2 ^ 11, 1, 1, 2567, 0⟩
abbrev steppedCost : Poly := ⟨9 * 2 ^ 44, 21 * 2 ^ 9, 0, 55 * 2 ^ 8, 1, 0, 1282, 0⟩
instance : _root_.Cost.Sub (ready k β j i l) (ready k β (j + 1) i l) := ⟨fun _ _ h => ⟨h.1.mono (Nat.le_succ _), h.2⟩⟩
instance {x : Broadcast G} [h : Ev E v x (common β) c m] : Ev E v x.list (sparse 0 vals) (.comp (placeCode 2) c) (m + 6) :=
  h.place 2 fun _ ⟨_, _, _, _, _, _, _, _, _, e, u⟩ => e ▸ u.2.2.1
instance {x : Broadcast G} [h : Ev E v x (common β) c m] : Ev E v x.audited picked (.comp (placeCode 5) c) (m + 12) :=
  h.place 5 fun _ ⟨_, _, _, _, _, _, _, _, _, e, u⟩ => e ▸ u.2.2.2.2.2.1
variable (k)
theorem turned_makes : Makes k (2 ^ 14) (fun β => such (Cost.both (wl (G := G) β) (Cost.both (sized (α := Prop) 2) (Cost.both spot (Cost.both (upto 32) (Cost.both (upto 32) picking)))))
    fun x => Sane (turned x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2)) (fun x => turned x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2) (fun β _ => wl β)
    ⟨2 ^ 16, 0, 0, 1, 0, 0, 0, 0⟩ := by
  apply Exists.intro; refine ⟨fun E β π _ x w h => ?_, ?_⟩
  · have : Has _ x w := ⟨h.1⟩
    have T : Ev E w (if x.2.1 then x.1.task.afterCommit else x.1.task) task _ _ := (Ev.wantCode (e := x.2.1)).branch (fun _ => test_zero)
      (fun g => (inferInstance : Ev E w x.1.task.afterCommit task _ _).as fun _ u => by rwa [if_pos g])
      fun g => (inferInstance : Ev E w x.1.task task _ _).as fun _ u => by rwa [if_neg g]
    have N : Ev E w (if x.2.1 then 17 else x.1.n) cnt _ _ := (Ev.wantCode (e := x.2.1)).branch (fun _ => test_zero)
      (fun g => (ev_num 17 301).as fun _ u => by rwa [if_pos g]) fun g => (inferInstance : Ev E w x.1.n cnt _ _).as fun _ u => by rwa [if_neg g]
    apply Ev.le
    · exact mkLink h.2
    · exact paid₀ E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem stepped_made : Made (2 ^ 22) fun g => ∀ E β π [Lends E G k β π] δ φ j (x : Link G × ℕ × Broadcast G × Private G) w,
    Cost.both (wl β) (Cost.both (sized β) (Cost.both (common β) (privAt x.1))) x w → Aged (j + 1) x.1 → x.1.n ≠ 0 → Brief x.2.2.1.list → ∀ l₀, core l₀ = core x.1 →
    Wt E δ β φ w (ready k β j x.2.1 l₀) (stepped x.1 x.2.1 x.2.2.1 x.2.2.2) out (wires k β (j + 1)) g (steppedCost.at β π φ + φ.show) := by
  apply Exists.intro; refine ⟨fun E β π _ δ φ j x w h hn n0 br l₀ e => ?_, ?_⟩
  · have : Has _ x w := ⟨h⟩
    apply wLe
    · beta_reduce; unfold stepped; apply wNext wLook; intro before
      apply wNext (wStep (evTrim Ev.want) Ev.want Ev.want); intro said
      apply wNext wLook; intro now
      apply wBind (ready k β (j + 1) x.2.1 l₀) (r := any)
      · apply wIte Ev.wantCode
        · intro _; apply wModify 0 (fun s _ _ => by unfold noted; cases now.a.2.head? <;> exact le_rfl); intro z; unfold noted
          apply evElim' inferInstance
          · exact (ev_snd z.ok).as fun _ => Sub.out _ _
          · exact fun y => ((rec_makes k).call (x := (z.a, x.1.party, x.1.digest, y.a.2, x.1.keys)) Ev.want).as fun _ u =>
              ⟨⟨u, z.ok.1.2.1.trans (Nat.le_succ _), (z.ok.1.2.mono (Nat.le_succ _)).2.1, Nat.succ_le_succ z.ok.1.2.2.2.1, z.ok.1.2.2.2.2⟩, z.ok.2⟩
        · exact fun _ => wPure Ev.want
      intro u
      apply wOnce (r' := spot) (x := atOf x.1 before.a now.a) (fun a => (turned x.1 (turns x.1 before.a now.a) a (liveOf x.1 a now.a)
        (takenOf x.1.task x.2.2.1.list (liveOf x.1 a now.a)) (picksOf a now.a)).put x.2.1 said.a)
      · beta_reduce; unfold atOf; exact (inferInstance : Ev E _ (before.a.1.length < now.a.1.length) _ _ _).branch (fun _ => test_zero)
          (fun g => by rw [if_pos g]; exact evInr Ev.want) fun g => by rw [if_neg g]; exact Ev.want
      intro a ea
      apply wOnce (x := liveOf x.1 a.a now.a) (fun n => (turned x.1 (turns x.1 before.a now.a) a.a n (takenOf x.1.task x.2.2.1.list n)
        (picksOf a.a now.a)).put x.2.1 said.a)
        ((live_makes k).call (x := (x.1, a.a, now.a)) Ev.want)
      intro n _
      apply wOnce (x := takenOf x.1.task x.2.2.1.list n.a) (fun d => (turned x.1 (turns x.1 before.a now.a) a.a n.a d (picksOf a.a now.a)).put
        x.2.1 said.a)
        ((taken_makes k).call (x := (x.1.task, x.2.2.1.list, n.a)) (evSuch br Ev.want))
      intro d _
      have := (picks_makes k).call (E := E) (x := (a.a, now.a))
        (v := pair (pair (pair (pair (pair (pair (pair w before.w) said.w) now.w) u.w) a.w) n.w) d.w) Ev.want
      apply wFrom (r' := Cost.both (wl β) (Cost.both (sized β) Code.said))
        (y := (turned x.1 (turns x.1 before.a now.a) a.a n.a d.a (picksOf a.a now.a), x.2.1, said.a))
      · exact evBoth ((turned_makes k).call (x := (x.1, turns x.1 before.a now.a, a.a, n.a, d.a, picksOf a.a now.a))
          (evSuch (by rw [ea]; exact h.1.2.turn n0 _ _ _ _ _) Ev.want)) Ev.want
      · exact fun u g => (put_made k).spec E β π δ φ (j + 1) _ u g ⟨by have := hn.1; unfold turned; dsimp only; split_ifs <;> omega,
          iff_of_false (by unfold turned; dsimp only; split_ifs; exacts [nofun, n0]) (mt hn.2.2 n0)⟩ l₀ (e.trans (core_turned (mt hn.2.2 n0) ..))
    · exact paidShow E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem rid_makes : Makes k (2 ^ 12) (fun β => Cost.both (task (G := G)) (common β)) (fun x => ridOn x.1 x.2) (fun _ _ => rid) ⟨2 ^ 18, 0, 0, 2, 0, 0, 0, 0⟩ := by
  apply Exists.intro; refine ⟨fun E β π _ x w h => ?_, ?_⟩
  · have : Has _ x w := ⟨h⟩
    have g : Ev E w ((seats x.1).map x.2.nonces).reverse (many (asKey ncode (2 ^ 21 + 1)) 256) _ _ :=
      Ev.revMap inferInstance fun j => (ev_nonce (β := β) Ev.want Ev.wantCode).as fun _ => nonce_key
    have g' : Ev E w ((seats x.1).map x.2.nonces).reverse.reverse _ _ _ := inferInstance
    have g₁ : Ev E w x.2.sid (sized 514) _ _ := inferInstance
    apply Ev.le
    · refine ((Ev.want (e := x.1) (r := task)).two (g₁.two g')).as ?_
      rintro _ ⟨u, _, rfl, p, _, u', rfl, ⟨rfl, q⟩, p'⟩
      obtain ⟨rfl, e⟩ := spine_of p'
      refine ⟨fun j => by simp [ridOn, mem_seats], ⟨?_, ?_⟩, p⟩
      · simp only [rkey, ridOn, p.1.1, List.reverse_reverse, List.map_map]
        congr 3; exact List.map_congr_left fun j e => by rw [if_pos (mem_seats.1 e)]; rfl
      · have := Nat.mul_le_mul_right (2 ^ 21 + 1 + 1) p'.1; have := p.1.2
        simp only [Val.size] at *; omega
    · exact paid₀ E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
abbrev auditsCost : Poly := ⟨51 * 2 ^ 42, 21 * 2 ^ 9, 0, 17 * 2 ^ 10, 1, 1, 1284, 0⟩
theorem audits_made : Made (2 ^ 22 + 2 ^ 21 + 2 ^ 20) fun g => ∀ E β π [Lends E G k β π] δ φ j
    (x : Link G × ℕ × Cut G × Wires G × Bytes × Bytes × Finset (Party G)) w,
    Cost.both (wl β) (Cost.both (sized β) (Cost.both cutRep (Cost.both (mated β) (Cost.both (sized β) (Cost.both dig seatSet))))) x w → x.1.n ≤ j + 18 → x.1.n ≠ 0 → (x.1.n = 1 ↔ x.1.rid = none) →
    Loose x.1.task x.2.2.1 → x.2.2.1.word.length ≤ 64 → ∀ l₀, core l₀ = core x.1 → Wt E δ β φ w (ready k β j x.2.1 l₀)
      (audits k x.1.task x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2) out (wires k β (j + 1)) g (auditsCost.at β π φ + φ.show) := by
  apply Exists.intro; refine ⟨fun E β π _ δ φ j x w h n n0 n1 lo wo l₀ e => ?_, ?_⟩
  · have : Has _ x w := ⟨h⟩
    apply wLe
    · unfold audits; apply wNext (r := stream)
      · apply wIte Ev.wantCode
        · intro _
          have : Ev E w x.2.2.1.word dig _ _ := evShort Ev.wantCode (by omega)
          exact wAsk (Ev.within Ev.wantCode ((bits₀ E (by decide +kernel))))
        · exact fun _ => wPure Ev.want
      intro a
      apply wOnce (fun r => seeding k x.1.task x.1 >>= fun o => stepped (marked x.1.task x.1 x.2.2.1 r o) x.2.1 r
        ⟨fun _ => none, (marked x.1.task x.1 x.2.2.1 r o).received x.2.2.1, x.2.2.2.2.2.2⟩)
        ((common_makes k).call (x := (x.1, x.2.2.1, x.2.2.2.1, a.a, x.2.2.2.2.1)) (evSuch lo Ev.want))
      intro r er; apply wNext (r := maybe cnt)
      · apply wIte Ev.wantCode
        · exact fun _ => wNext (wSource Ev.want) fun _ => wMap wSeed fun z => Ev.want
        · exact fun _ => wPure Ev.want
      intro o
      apply wOnce (x := marked x.1.task x.1 x.2.2.1 r.a o.a) (r' := wl β) (fun l => stepped l x.2.1 r.a ⟨fun _ => none, l.received x.2.2.1, x.2.2.2.2.2.2⟩)
      · have : Ev E (pair (pair (pair w a.w) r.w) o.w) x.2.2.1.word dig _ _ := evShort Ev.wantCode (by omega)
        have := (rid_makes k).call (E := E) (v := pair (pair (pair w a.w) r.w) o.w) (x := (x.1.task, r.a)) Ev.want
        exact mkLink h.1.2
      intro l el
      apply wFrom (r' := Cost.both (wl β) (Cost.both (sized β) (Cost.both (common β) (privAt l.a))))
        (y := (l.a, x.2.1, r.a, ⟨fun _ => none, l.a.received x.2.2.1, x.2.2.2.2.2.2⟩))
      · have lo' : Loose l.a.task x.2.2.1 := el ▸ lo
        exact evBoth Ev.want (evBoth Ev.want (evBoth Ev.want ((priv_makes k).call (x := (l.a, x.2.2.1, x.2.2.2.2.2.2)) (evSuch lo' Ev.want))))
      · exact fun u g => (stepped_made k).spec E β π δ φ j _ u g (el ▸ ⟨n, iff_of_false n0 (by
          simp only [marked]; split_ifs with q; exacts [nofun, mt n1.2 q])⟩) (el ▸ n0) (er ▸ lo.brief _ _) l₀ (el ▸ e.trans (core_marked n1 ..))
    · exact paidShow E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
end MoulinMajority.Adaptive.OnBytes.Code.Wire
