import Gyre.Party.Many.Proof.ReceiveCore
import Gyre.Party.Many.Proof.Marked
/-! # The move receive -/
noncomputable section
namespace Gyre.Party.Many
open Common Gyre.Circuit Gyre.Engine Classical Finset
open Gyre.Keyed (Key Digest)
open Gyre.Records (Seeds Service Book Public)
open Gyre.Records.Typed (In Record Held everyone)
open Gyre.Reshare (pick)
variable [Width] {p : Setup} {κ : Fixed} {K : ℕ} {H : Bytes → Out} {E : Rho → Mat} {Ends : Rho → Prop} {gt : (x : In p (primitives p κ K)) → x.Out}
  {gp : Table} {v : Locks p K} {z : Ring p (primitives p κ K)} {x : Drawn.State p} {d : Desk p} {s : TState p κ K} {b : TBook p κ K}
  {c next : Committee} {n : Record p (primitives p κ K)} {j : Party p} {old : Sharing} {u : Bytes} {a : ℕ} {dec : Decoder} {cs : Unread}
namespace Receive

theorem desk_had (m : Mirror H E Ends gt gp v z.toSeeds x d s b) : d.state.had id j u ↔ x.had (·.sharing) j u := by
  simp only [State.had, Desk.state, m.disk.1, List.mem_map, exists_exists_and_eq_and]; rfl
omit [Width] in
theorem refuses {O me x i link held e} (h : gifts O me x i link held u = .error e) : receive O dec me x i link held u = .error e := by
  rw [receive, h]; rfl
omit [Width] in
theorem takes {O me i link held l wide} (h : gifts O me ((Job.reshare old.name next cs).task c wide (some old)) i link held u = .ok l) :
    receive O dec me ((Job.reshare old.name next cs).task c wide (some old)) i link held u = (dec c.f 1280 l).elim (.error .tooFew) fun g =>
      .ok (⟨made O (u.take 64) (cut u 64 64) old.rho old.t, next.name O, i, wide,
        fun k => (through ((g.take (c.f + 1)).map (·.1)) (g.map (·.2)) 0 1280).getD k 0, link⟩,
        me.sign O "gyre/stored" (O.digest 25 ((made O (u.take 64) (cut u 64 64) old.rho old.t).name ++ next.name O))) := by
  rw [receive, h]
  show (match (some old, some next, dec c.f 1280 l) with | (some old, some next, some g) => _ | _ => _) = _
  cases dec c.f 1280 l <;> rfl
theorem gifts_ora (w R) (me i held) : gifts (ora κ gt gp v next a w R) me ((Job.reshare old.name next cs).task c wd (some old)) i [] held u =
    if ¬ (((Job.reshare old.name next cs).task c wd (some old)).Valid (seen κ gt gp) ∧ i ∈ next.all ∧ next.keys.getD (i - 1) [] = me.vk ∧ held = none ∧
      κ.kemKey (List.ofFn (nth v.kem a)) = next.linkKey i) then throw .notApproved else (parties u 128 c.all).elim (throw .malformed) fun givers =>
      if u.length ≠ 129 + givers.length * (1 + giftSize next.keys.length) then throw .malformed
      else pure (opening (ora κ gt gp v next a w 0) ((Job.reshare old.name next cs).task c wd (some old)) next.keys.length i [] givers u) :=
  gifts_eq me rfl rfl i [] held
variable (κ gt gp v x Ends c next j old u) in
/-- The tests of the game. -/
def Guard : Prop := (u.length < 2 ^ 62 ∧ 128 ≤ u.length ∧ Formed p c ∧ Formed p next ∧ Fit κ v.ids c ∧ Ends old.rho) ∧
  ¬ x.had (·.sharing) j (made (seen κ gt gp) (u.take 64) (cut u 64 64) old.rho old.t).name
variable (κ H E Ends gt gp v x dec c next j old u cs) in
def left : PMF (Except Abort Bytes × Drawn.State p) :=
  fixed (fun _ => ()) (Drawn.answer κ K v.ids (glued κ wd gt gp) H E Ends dec wd v.toVault (.receive j c old next u cs) x)
theorem left_no (h : ¬ Guard κ Ends gt gp v x c next j old u ∨ x.slot j (next.purpose (seen κ gt gp)) = none) :
    left κ H E Ends gt gp v x c next j old u dec cs = .pure (throw .outOfTurn, x) := by
  simp only [left, Drawn.answer]
  rcases e : x.slot j (next.purpose (seen κ gt gp)) with _ | a
  · rfl
  · exact congrArg (fixed _) (if_neg fun q => h.elim (· ⟨⟨q.1, q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2.1, q.2.2.2.2.2.1⟩, q.2.2.2.2.2.2⟩)
      fun n => by rw [e] at n; cases n)
variable (κ gt gp v c next j old u a cs) in
/-- The gifts that open, or why the message is refused. -/
def offered (R : Seed → Seed32) (held : Option Share) : Except Abort (List (ℕ × List Fq)) :=
  gifts (ora κ gt gp v next a ⟨0, 0, 0, 0, 0⟩ R) { identity κ v.ids j [] with coins := [] } ((Job.reshare old.name next cs).task c wd (some old))
    (place κ v.ids j next) [] held u
theorem left_go (g : Guard κ Ends gt gp v x c next j old u) (h : x.slot j (next.purpose (seen κ gt gp)) = some a) :
    left κ H E Ends gt gp v x c next j old u dec cs =
      (unif (Seed → Seed32)).map fun R => match receive (ora κ gt gp v next a ⟨0, 0, 0, 0, 0⟩ R) dec { identity κ v.ids j [] with coins := [] }
          ((Job.reshare old.name next cs).task c wd (some old)) (place κ v.ids j next) [] ((x.held a).map (·.held)) u with
        | .ok y => let k := x.disk.find? (·.held.sharing = old)
          (pure y.2, { x with disk := x.disk ++ [⟨j, a, y.1, next, k.elim old.name (·.root), k.elim True (·.fit) ∧ Fit κ v.ids next⟩] })
        | .error e => (throw e, x) := by
  simp only [left, Drawn.answer, h, Option.elim_some]
  rw [if_pos ⟨g.1.1, g.1.2.1, g.1.2.2.1, g.1.2.2.2.1, g.1.2.2.2.2.1, g.1.2.2.2.2.2, g.2⟩]
  rfl
theorem left_error (g : Guard κ Ends gt gp v x c next j old u) (h : x.slot j (next.purpose (seen κ gt gp)) = some a) {e}
    (k : ∀ R, offered κ gt gp v c next j old u a cs R ((x.held a).map (·.held)) = .error e) :
    left κ H E Ends gt gp v x c next j old u dec cs = .pure (throw e, x) := by
  rw [left_go g h]
  simp only [refuses (k _)]
  exact PMF.map_const _ _
end Receive
open Receive

theorem moves_receive (co : Coded wd p) (sz : Sizes κ) (good : Decoder.Good dec) (j c old next u cs) :
    MoveMarks κ K H E Ends dec (.receive j c old next u cs : Move p) := marks_of fun gt gp v z x d s _ b G m => by
  have stay (e : Abort) {d' k} (g : Grown d d') : Coupled (fun (l : Except Abort Bytes × Drawn.State p)
      (r : ((Except Abort Bytes × Desk p) × TState p κ K × Prop) × TBook p κ K) => (r.1.1.2.twin ∨ Twin κ r.1.2.1 ∨ r.1.2.2) ∨
        (l.1 = r.1.1.1 ∧ Mirror H E Ends gt gp v z.toSeeds l.2 r.1.1.2 r.1.2.1 r.2)) 1 0 (.pure (throw e, x)) (.pure (((throw e, d'), s, k), b)) :=
    Coupled.pure (.inr ⟨rfl, m.grown g⟩)
  have vk := (G.root.sk j []).2
  have fit : (c.keys.countP fun k => ∀ l ∉ p.C, (show Bytes from z.public l) ≠ k) ≤ c.f ↔ Fit κ v.ids c :=
    .of_eq (congrArg (· ≤ c.f) (List.countP_congr fun k _ => by simp only [decide_eq_true_eq, (G.root.sk _ []).2]))
  show Coupled _ _ _ (left κ H E Ends gt gp v x c next j old u dec cs) _
  simp only [answerB, rm_get, fit]
  split <;> rename_i g₀
  · rw [left_no (.inl fun g => g₀ g.1)]; exact stay _ (.refl d)
  replace g₀ := not_not.1 g₀
  refine (notes_kept 4 _).mark fun d₁ _ g₁ k₁ => (notes_kept 5 _).mark fun d₂ _ g₂ k₂ => ?_
  split <;> rename_i had
  · rw [left_no (.inl fun g => g.2 ((desk_had m).1 had))]; exact stay _ (g₁.trans g₂)
  have g : Guard κ Ends gt gp v x c next j old u := ⟨g₀, fun q => had ((desk_had m).2 q)⟩
  refine (notes_purpose next).mark fun d₃ _ g₃ _ => ?_
  rw [m.slot_eq]
  rcases ha : x.slot j (next.purpose (seen κ gt gp)) with _ | a
  · rw [left_no (.inr ha)]; exact stay _ (g₁.trans (g₂.trans g₃))
  refine (notes_task (x := (Job.reshare old.name next cs).task c wd (some old)) (by simp [Job.task])).mark fun d₄ _ g₅ _ => ?_
  have g₄ := g₁.trans (g₂.trans (g₃.trans g₅))
  obtain ⟨e, he, rfl, pu, de⟩ := m.slot_some ha
  have lt : a < K := (List.getElem?_eq_some_iff.1 he).1.trans_le m.slots.room
  obtain ⟨hC, ek⟩ := m.slots.keys ⟨a, lt⟩ e he
  have own : κ.kemKey (List.ofFn (nth v.kem a)) = e.2.2.2 := by
    rw [ek, nth, dif_pos lt]; exact (congrArg Prod.fst (G.root.kem ⟨a, lt⟩)).symm
  have pl : place κ v.ids e.1 next = next.keys.idxOf (show Bytes from z.public e.1) + 1 := by rw [place, vk]
  have off (R held) : offered κ gt gp v c next e.1 old u a cs R held = _ := gifts_ora ⟨0, 0, 0, 0, 0⟩ R _ _ held
  rw [← pl, m.held_eq, de]
  split <;> rename_i q
  · rw [left_error g ha (e := .notApproved) fun R => (off R _).trans (if_pos fun w => q ⟨w.1, w.2.1, by
      rw [Option.map_eq_none_iff.1 w.2.2.2.1]; rfl, _, rfl, own.symm.trans w.2.2.2.2⟩)]
    exact stay _ g₄
  obtain ⟨V, mem, free, _, ⟨⟩, key⟩ := not_not.1 q
  have free : (x.held a).map (·.held) = none := by cases w : x.held a; rfl; rw [w] at free; cases free
  have N : Seated gt gp z.public next _ := ⟨rfl, (V.2.2.1 next rfl).1, g₀.2.2.2.1, co.2.1⟩
  have S : Seated gt gp z.public c _ := ⟨rfl, V.1, g₀.2.2.1, co.2.1⟩
  obtain ⟨hj, nj⟩ := rec_place (pub := z.public) N.seatable G.root.apart hC (pl ▸ mem)
  rw [← pl] at nj
  replace off (R) := (off R none).trans (if_neg (not_not.2 ⟨V, mem, nj ▸ (N.honest hj hC).trans vk.symm, rfl, own.trans key⟩))
  rcases hg : parties u 128 c.all with _ | givers
  · rw [left_error g ha (e := .malformed) fun R => by rw [free, off, hg]; rfl]; exact stay _ g₄
  dsimp only
  split <;> rename_i len
  · rw [left_error g ha (e := .malformed) fun R => by rw [free, off, hg]; exact if_pos len]; exact stay _ g₄
  simp only [hg, Option.elim_some, if_neg len] at off
  replace len := not_not.1 len
  have ids : ∀ j ∉ p.C, z.public j = (identity κ v.ids j []).vk := fun j _ => (G.root.sk j []).2.symm
  have org : next.origin = old.name := V.2.2.2.2.1 next rfl old rfl
  have L := lists (v := v) (cs := cs) sz S N org hj ⟨a, lt⟩ ⟨0, 0, 0, 0, 0⟩ 0 g₀.2.1 hg len
  have ke : ((sheet κ K next).seated z.public).keys e.1 = e.2.2.2 := by rw [N.keys hj, nj]; exact key.symm
  have pe : purposeOf gt ((sheet κ K next).seated z.public) = e.2.1 := digestBytes_inj.1 ((purpose_eq N).symm.trans pu.symm)
  obtain ⟨_, sl⟩ := m.slots.find he (P := fun y => y.1 = e.1 ∧ y.2.1 = purposeOf gt ((sheet κ K next).seated z.public) ∧
    y.2.2.2 = ((sheet κ K next).seated z.public).keys e.1) ⟨rfl, pe.symm, ke.symm⟩ fun y q => ⟨q.1, q.2.1.trans pe⟩
  have fitc := (rec_fit S.seatable ids).2 g₀.2.2.2.2.1
  obtain ⟨law, off'⟩ := law_receive (gt := gt) (pub := z.public) (mat := mat E) (Γ := su) (H := H) (E := E) (key := (old.rho, old.t))
    (h := fixedN gt (tabSvc z)) (s := b) (t := s) (who := sheet κ K c) (c := sheet κ K next) (n := (byte cs.1, byte cs.2))
    (sid := digestOf (u.take 64)) (V := digestOf (cut u 64 64)) (gifts := giftsIn κ K ((sheet κ K c).seated z.public).com next.keys.length givers u)
    (links := linkSigs κ K ((sheet κ K next).seated z.public).com next) (dk := List.ofFn (v.kem ⟨a, lt⟩)) (fun _ q => rc_calm (o := false) (Records.Typed.calm_ask q))
    (fun i hi y σ => (rc_calm (o := false) (c := Records.Typed.use (.verify i y σ)) ⟨trivial, fun _ => trivial⟩).trans (congrArg (fun y => PMF.pure (y, b)) (if_neg hi)))
    (fun ct => (rc_calm (o := true) (c := Records.Typed.use (.decaps _ ct)) ⟨rfl, fun _ => trivial⟩).trans (congrArg (fun y => PMF.pure ((primitives p κ K).opens y ct, b))
      (congrArg Prod.snd (G.root.kem ⟨a, lt⟩)))) sl (rc_calm (o := false) (calm_sound' ..))
    (by have := N.sound (b := b); rwa [purpose_eq N, digest_back] at this)
    ⟨by rw [← digest_back (nameOf gt _), ← name_eq S]; exact congrArg digestOf (V.2.2.1 next rfl).2, hj, S.ok, fitc⟩
  rw [nj] at L law off'
  by_cases ag : Agree c.f (opening (ora κ gt gp v next a ⟨0, 0, 0, 0, 0⟩ 0) ((Job.reshare old.name next cs).task c wd (some old)) next.keys.length
    (place κ v.ids e.1 next) [] givers u)
  swap
  · exact .of_forall _ fun r hr _ => .inl (.inr (.inr (rm_marks _ (off' (fun q => ag (L.agree S.ok fitc q)) _) r hr)))
  refine rm_of (Coupled.mono (Rel := fun l r => l.1 = r.1.1.1 ∧ Mirror H E Ends gt gp v z.toSeeds l.2 r.1.1.2 r.1.2 r.2) ?_ (fun _ _ q _ => .inr q) le_rfl le_rfl)
  rw [rt_move, rc, law, left_go g ha, L.pick_eq S.ok ag (decodes good S hg)]
  simp only [free, takes (off _)]
  generalize dec c.f 1280 _ = y
  rcases y with _ | y
  · exact Eq.mpr (congrArg₂ (Coupled _ 1 0) (PMF.map_const _ _) (PMF.pure_bind _ _)) (Coupled.pure ⟨rfl, m.grown g₄⟩)
  obtain ⟨d₅, g₆, k₃, e₅⟩ := notes_record (gt := gt) (gp := gp) next d₄
  obtain ⟨d₆, g₇, -, e₆⟩ := notes_sig (gt := gt) (gp := gp) 25
    ((made (seen κ gt gp) (u.take 64) (cut u 64 64) old.rho old.t).name ++ next.name (seen κ gt gp)) d₅
  have nm := made_eq (gt := gt) (gp := gp) g₀.2.1 old.rho old.t
  generalize hk : arrived gt (s.disk.map (·.1)) e.1 (old.rho, old.t) ((sheet κ K next).seated z.public) (digestOf (u.take 64)) (digestOf (cut u 64 64)) = k
  have dg : (seen κ gt gp).digest 25 ((made (seen κ gt gp) (u.take 64) (cut u 64 64) old.rho old.t).name ++ next.name (seen κ gt gp)) =
      digestBytes (gt (.hash (.receipt k.name k.committee))) := by
    rw [nm, name_eq N, ← hk]; exact seen_digest rfl trivial (by simp)
  simp only [Option.map_some, Option.elim_some]
  rw [PMF.bind_map, ← rc, rc_use]
  refine couple_sign hC _ (fun i => (digestBytes (gt (.hash (.receipt k.name k.committee)))).getD i.val 0) fun R =>
    ⟨_, (rt_bind _ _).trans ((congrArg (PMF.bind · _) (e₅ ..)).trans ((PMF.pure_bind _ _).trans ((rt_bind _ _).trans
      ((congrArg (PMF.bind · _) (e₆ ..)).trans (PMF.pure_bind _ _))))), ?_, ?_⟩
  · exact congrArg pure ((congrArg (fun y => (seen κ gt gp).sign _ _ y (List.ofFn (R fun k => y.getD k.val 0))) dg).trans
      ((sign_seen _ _ .stored _ _).trans (by rw [(G.root.sk e.1 []).1]; rfl)))
  subst hk
  have o := origin m g₀.2.2.2.2.2 (old := old) (o := digestOf next.origin) ((bytes_back N.formed.2.1).trans org)
  have late := g₃.trans (g₅.trans (g₆.trans g₇))
  refine Receive.arrive ((m.grown (g₄.trans (g₆.trans g₇))).signed _) (k := ⟨e.1, a, ⟨made (seen κ gt gp) _ _ old.rho old.t, next.name (seen κ gt gp), _, wd, _, []⟩,
    next, _, _⟩) ⟨⟨rfl, hC, hj, nj.symm⟩, ⟨congrArg (Sharing.mk _ _) nm, rfl, rfl⟩, N, ⟨purpose_eq N, name_eq N, rfl⟩, ⟨e, he, rfl, pe.symm⟩,
      o.1, and_congr o.2 (rec_fit N.seatable ids).symm⟩ g₀.2.2.2.2.2 And.right g.2 ⟨k₁ _ (g₂.trans late).kept ?_, u.take 64 ++ cut u 64 64, ?_, ?_⟩
    (k₃ _ g₇.kept N.formed)
  · rw [List.length_append, pack_length, List.length_ofFn, List.length_ofFn]; norm_num [packedLen]
  · rw [← take_halves, List.length_take]; exact min_eq_left g₀.2.1
  · exact nm ▸ k₂ _ late.kept (by rw [← take_halves, List.length_append, length_digest, List.length_take]; omega)
end Gyre.Party.Many
