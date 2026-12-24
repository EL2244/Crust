import Refine.Glaze.Proof.Reasons.Tools
/-! # Reasons in the steps of a pool -/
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
variable {Y : Setup} {g : Y.Tables} {S : Finset (Party Y.ρ)} {a p : Pool}

/-- Two outcomes with one reason, or with pools that have the same public values. -/
def Matching : Except Abort (Bytes × Pool) → Except Abort (Bytes × Pool) → Prop
  | .error e, .error e' => e = e'
  | .ok x, .ok y => Shadows x.2 y.2
  | _, _ => False
theorem echo_alike (h : Shadows a p) (m) : Matching (a.echo m) (p.echo m) := by
  have l := h.link
  unfold Pool.echo
  cases ea : a.link <;> cases ep : p.link <;> rw [ea, ep] at l <;> first | exact l.elim | exact rfl | skip
  simp only [h.named.2.1, h.named.2.2.1, h.own.1, h.own.2.1, h.own.2.2]
  cases (Parse.many 64 (3 * p.set.length)).all m
  · exact rfl
  simp only [bind, Except.bind, need]
  split_ifs
  · exact { h with named := ⟨h.named.1, rfl, rfl, h.named.2.2.2⟩, own := ⟨h.own.1, rfl, rfl⟩, lines := ⟨rfl, rfl, rfl⟩, link := trivial }
  · exact rfl
theorem link_alike (h : Shadows a p) (m) : Matching (a.openLinks m) (p.openLinks m) := by
  have l := h.link
  unfold Pool.openLinks
  cases ea : a.link <;> cases ep : p.link <;> rw [ea, ep] at l <;> first | exact l.elim | exact rfl | skip
  simp only [l.2]
  cases (Parse.elements _).all m
  · exact rfl
  · exact { h with link := l.1 }
theorem settle_alike (h : Shadows a p) (m) : Matching (a.settle m) (p.settle m) := by
  have l := h.link
  unfold Pool.settle
  cases ea : a.link <;> cases ep : p.link <;> rw [ea, ep] at l <;> first | exact l.elim | exact rfl | skip
  simp only [h.named.2.1, h.named.2.2.1, l.2]
  cases (Parse.many 64 p.set.length).all m
  · exact rfl
  simp only [bind, Except.bind, need]
  split_ifs
  · exact { h with named := ⟨h.named.1, rfl, rfl, h.named.2.2.2⟩, link := ⟨l.1, rfl⟩ }
  · exact rfl
theorem of_alike {σ σ' : Signer} {y} (hp : p ∈ σ.pool) (h : Shadows a p) {x : Pool → Except Abort (Bytes × Pool)} (l : Matching (x a) (x p))
    (e : (σ.onPool fun p => Run.keep p (x p : Except _ _)) = some (y, σ')) :
    (∀ e, y = .error e → reasonOf (x a) = e) ∧ Option.Rel Shadows (match y with | .ok _ => (x a).toOption.map (·.2) | .error _ => some a) σ'.pool := by
  rcases kept_step hp e with ⟨e, rfl, w, z⟩ | ⟨o, q, rfl, w, z⟩ <;> rw [run_lift] at w <;> rw [Option.some.inj w] at l <;> rw [z] <;>
    cases ea : x a <;> rw [ea] at l <;> first | exact l.elim | skip
  · exact ⟨fun _ w => by cases w; exact l, .some h⟩
  · exact ⟨nofun, .some l⟩

theorem secrets_reason {O : Outside} {l : String} (vals : p.set = across (G := Y.G) S (·.val)) (h : Shadows a p) {commits m e}
    (ask : Party Y.ρ → B32 → Above₅ Y Dig) (val : Party Y.ρ → B32 → Dig) (hy : ∀ j x, Yields g (ask j x) (val j x))
    (hv : ∀ j x, str (val j x) = digest O.H l [p.id, two j, str x]) (w : p.secrets O l commits m = .error e) :
    Yields g (match (Parse.many 32 a.set.length).all m with
      | .ok x => missed S a (fun j => ask j (cut 32 (placeIn a x j))) commits
      | _ => pure .malformed) e := by
  have card : p.set.length = S.card := by rw [vals, across_length]
  rw [h.named.2.1]
  unfold Pool.secrets at w
  rcases hx : (Parse.many 32 p.set.length).all m with e' | x <;> rw [hx] at w
  · cases w
    unfold Parse.all at hx
    split at hx <;> cases hx
    rfl
  obtain ⟨n, wl, -⟩ := Parse.lists_of hx
  obtain ⟨f, rfl⟩ := exists_strs (G := Y.G) (S := S) (n.trans card) wl
  have := missed_yields h (fun j => ask j (cut 32 (placeIn a (across (G := Y.G) S fun j => str (f j)) j))) (fun j => val j (f j))
    (fun j hj => by rw [placeIn_across (h.named.2.1.trans vals) hj, cut_str]; exact hy _ _) commits
  have em : (List.range p.set.length).map (fun k => digest O.H l [p.id, two p.set[k]!, (across (G := Y.G) S fun j => str (f j))[k]!]) =
      across (G := Y.G) S fun j => str (val j (f j)) := by
    rw [card]; exact range_across (G := Y.G) (S := S) fun k j c => by rw [vals, c.get, c.get, hv]
  simp only [bind, Except.bind, em] at w
  split at w <;> cases w
  rename_i w
  rwa [w] at this
theorem lift_err {α β : Type} {x : Except Abort α} {f : α → Run β} {e} (h : ((x : Run α) >>= f).run = some (.error e)) :
    x = .error e ∨ ∃ v, x = .ok v ∧ (f v).run = some (.error e) := by
  cases x with
  | error e => exact .inl (by cases h; rfl)
  | ok v => exact .inr ⟨v, rfl, h⟩
theorem opt_err {α β : Type} {x : Option α} {f : α → Run β} {e} (h : ((x : Run α) >>= f).run = some (.error e)) :
    ∃ v, (f v).run = some (.error e) := by
  cases x with
  | none => cases h
  | some v => exact ⟨v, h⟩
theorem drop_strs {n} (f : Party Y.ρ → Fin n → Fin 256) {j} (hj : j ∈ S) (r : Bytes) :
    cut n (((across (G := Y.G) S fun j => str (f j)).flatten ++ r).drop (n * (across (G := Y.G) S (·.val)).idxOf j.val)) = f j := by
  have c := at_idx hj
  generalize (across (G := Y.G) S (·.val)).idxOf j.val = k at c
  unfold At at c
  rw [across_eq]
  generalize members (G := Y.G) S = L at c
  induction L generalizing k with
  | nil => cases c
  | cons x L ih =>
    cases k with
    | zero => cases c; simpa [List.append_assoc] using cut_app (f j) _
    | succ k =>
      rw [List.map_cons, List.flatten_cons, List.append_assoc, show n * (k + 1) = (str (f x)).length + n * k by simp; ring, ← List.drop_drop,
        List.drop_left]
      exact ih k c

theorem sees_rounds : Sees (· matches .retire _ | .echo _ | .toss _ | .link _ | .check _ | .settle _ | .ready _) := by
  intro Y K g pub dealt s t c hg _ sim i S x hx hi p hp a h seed f y σ' e
  have R := K.reads g 0 hg
  obtain ⟨id, hd, r, mm, sz, rs, sm, L⟩ := sim.live hi hp
  have aid : cut 32 a.id = id := by rw [h.named.1, L.named.1, cut_str]
  have aset := h.named.2.1.trans L.named.2.1
  have lk := h.link
  set O := programsFor (K.X g 0) (dealt i) i S f
  cases x <;> first | cases hx | skip
  · rcases kept_step hp e with ⟨e, rfl, w, z⟩ | ⟨o, q, rfl, w, z⟩ <;> rw [z]
    · refine ⟨fun e' v => ?_, _, rfl, .some h⟩
      cases v
      rw [run_lift, Pool.retire, need] at w
      split at w <;> cases w
      rfl
    · refine ⟨nofun, _, rfl, .some ?_⟩
      rw [run_lift, Pool.retire, need] at w
      split at w <;> cases w
      exact (h.put _ (x := .used) (y := .used) trivial).wipe ..
  · obtain ⟨u, v⟩ := of_alike hp h (echo_alike h _) e
    exact ⟨u, _, by cases y <;> rfl, v⟩
  · rename_i m
    rcases kept_step hp e with ⟨e, rfl, w, z⟩ | ⟨o, q, rfl, w, z⟩ <;> rw [z]
    · refine ⟨fun e' v => ?_, _, rfl, .some h⟩
      cases v
      unfold Pool.tossed at w
      rw [reason]
      cases ea : a.link <;> cases ep : p.link <;> rw [ea, ep] at lk <;> rw [ep] at w <;> first | exact lk.elim | (cases w; rfl) | skip
      rcases lift_err w with w | ⟨_, -, w⟩
      · have := secrets_reason L.named.2.1 h (fun j x => look₂ (.tossCommit id j x)) (fun j x => g (.inl (.inr (.inl (.inr (.tossCommit id j x))))))
          (fun _ _ => rfl) (fun j x => by rw [prog_digest _ _ _ _ _ (by decide), L.named.1]; exact R.gives (.inl (.inr (.inl (.inr (.tossCommit ..)))))) w
        rw [aid, h.lines.2.1]
        revert this; cases (Parse.many 32 a.set.length).all m <;> exact fun x => x
      · obtain ⟨_, w⟩ := opt_err w; cases w
    · obtain ⟨hl, x, tt, ⟨⟨n, wl, rfl⟩, -⟩, ⟨hlam, hseed⟩, tl, -, rfl⟩ := tossed_told w
      obtain ⟨u, rfl⟩ := exists_strs (G := Y.G) (S := S) (n.trans L.card) wl
      obtain ⟨l1, l2, l3⟩ := L.lines (by simp [hl])
      let zs : Ora₂ Y.G := .toss (trAt g pub.1) id (onSet S fun l => ((r.lines l).1, (r.lines l).2.1, u l))
      have es : str (g (.inl (.inr (.inl (.inr zs))))) = tt.seed := by
        have : str (g (.inl (.inr (.inl (.inr zs))))) = _ := R.gives (.inl (.inr (.inl (.inr zs))))
          (by rw [trAt, Common.take, List.length_take, List.length_ofFn]; rfl)
        rw [this, hseed, prog_digest _ _ _ _ _ (by decide), trAt_eq R, (sim.keys i).1, L.named.1, given_onSet, List.flatMap_def, List.flatMap_def,
          across_map, L.card, range_across (G := Y.G) (S := S) fun l j a => by rw [L.named.2.1, l1, l2, a.get, a.get, a.get, a.get]]
        rfl
      have el : four (g (.inl (.inr (.inl (.inr (.link (g (.inl (.inr (.inl (.inr zs))))))))))) = tt.lambda := by
        have : linkChallenge _ _ = _ := R.gives (.inl (.inr (.inl (.inr (.link (g (.inl (.inr (.inl (.inr zs))))))))))
        unfold linkChallenge stream at hlam this
        rw [prog_H _ _ _ _ _ (by decide), ← es, this] at hlam
        exact Option.some.inj hlam
      have eo : (onSet (Γ := Y.G) S fun j => (cut 64 (placeIn a a.roots j), cut 64 (placeIn a a.tossCommits j),
          cut 32 ((across (G := Y.G) S fun j => str (u j)).flatten.drop (32 * a.set.idxOf j.val)))) =
          onSet S fun l => ((r.lines l).1, (r.lines l).2.1, u l) := funext fun j => by
        unfold onSet; split
        · rename_i hj
          have := drop_strs u hj []
          rw [List.append_nil] at this
          beta_reduce
          rw [h.lines.1, h.lines.2.1, l1, l2, placeIn_across aset hj, placeIn_across aset hj, cut_str, cut_str, aset, this]
        · rfl
      refine ⟨nofun, some { a with link := .tossed ⟨tt.seed, tt.lambda, .replicate (a.blocks * Y.ρ.K) 0⟩ }, ?_,
        .some { h with link := ⟨⟨rfl, rfl⟩, by simp [tl, L.lengths.1, sz, h.named.2.2.2, L.named.2.2.2]⟩ }⟩
      rw [watched, aid, ← es, ← el]
      exact (Yields.look _).bind (by rw [eo]; exact (Yields.look _).bind ((Yields.look _).bind rfl))
  · obtain ⟨u, v⟩ := of_alike hp h (link_alike h _) e
    exact ⟨u, _, by cases y <;> rfl, v⟩
  · rename_i m
    rcases kept_step hp e with ⟨e, rfl, w, z⟩ | ⟨o, q, rfl, w, z⟩ <;> rw [z]
    · refine ⟨fun e' v => ?_, _, rfl, .some h⟩
      cases v
      unfold Pool.check at w
      rw [reason]
      cases ea : a.link <;> cases ep : p.link <;> rw [ea, ep] at lk <;> rw [ep] at w <;> first | exact lk.elim | (cases w; rfl) | skip
      rcases lift_err w with w | ⟨_, -, w⟩
      · have := secrets_reason L.named.2.1 h (fun j x => look₂ (.checkCommit id j x)) (fun j x => g (.inl (.inr (.inl (.inr (.checkCommit id j x))))))
          (fun _ _ => rfl) (fun j x => by rw [prog_digest _ _ _ _ _ (by decide), L.named.1]; exact R.gives (.inl (.inr (.inl (.inr (.checkCommit ..)))))) w
        rw [aid, h.lines.2.2]
        revert this; cases (Parse.many 32 a.set.length).all m <;> exact fun x => x
      · obtain ⟨_, w⟩ := opt_err w; obtain ⟨_, w⟩ := opt_err w; cases w
    · obtain ⟨tt, _, _, _, hl, -, -, -, rfl⟩ := check_told w
      rw [hl] at lk
      cases ea : a.link <;> rw [ea] at lk <;> first | exact lk.elim | skip
      rename_i ta
      exact ⟨nofun, some { a with link := .committed ta 0 [] o }, by rw [watched, ea]; rfl, .some { h with link := ⟨lk, rfl⟩ }⟩
  · obtain ⟨u, v⟩ := of_alike hp h (settle_alike h _) e
    exact ⟨u, _, by cases y <;> rfl, v⟩
  rename_i m
  simp only [Request.call, Signer.step, Signer.ready, Option.mem_def.1 hp, Option.some.injEq] at e
  have form (u : Party Y.ρ → Glaze.Game.Ext × B32) (x cm) (hl : p.link = .settling x cm) := opened_at (d := dealt i) R L f u hl
  cases ea : a.link <;> cases ep : p.link <;> rw [ea, ep] at lk <;> first
    | (rw [Pool.opened, ep] at e; cases e; exact ⟨fun _ v => (by cases v; rw [reason, ea]; rfl), _, rfl, by rw [hp]; exact .some h⟩)
    | (exact False.elim lk) | skip
  obtain ⟨lk, rfl⟩ := lk
  rename_i ta cm tp
  rw [reason, ea]
  rcases eu : anyOf fun x : Party Y.ρ → Glaze.Game.Ext × B32 =>
    m = (across (G := Y.G) S fun j => putF3 (ext (x j).1) ++ str (x j).2).flatten with _ | u
  · rw [opened_bad L ep (anyOf_none eu)] at e
    cases e
    exact ⟨fun _ v => by cases v; rfl, _, rfl, by rw [hp]; exact .some h⟩
  obtain rfl := anyOf_some eu
  have my := missed_yields (S := S) h (fun j => look₂ (.shareCommit id j (u j).1 (u j).2))
    (fun j => g (.inl (.inr (.inl (.inr (.shareCommit id j (u j).1 (u j).2)))))) (fun _ _ => rfl) cm
  rw [form u _ _ ep] at e
  rw [aid]
  cases eo : p.opens _ cm <;> rw [eo] at e my
  · rename_i er
    cases e
    refine ⟨fun _ v => by cases v; exact my, some a, ?_, by rw [hp]; exact .some h⟩
    unfold Pool.opens at eo
    split at eo <;> cases eo
    split <;> rfl
  · simp only [Except.map] at e
    split at e <;> cases e
    · exact ⟨nofun, some { a with link := .ready, toss := some ta }, by rw [watched, ea]; rfl, .some { h with link := trivial, toss := .some lk }⟩
    · exact ⟨fun _ v => by cases v; exact my, none, rfl, .none⟩

end Refine.Glaze.Play
