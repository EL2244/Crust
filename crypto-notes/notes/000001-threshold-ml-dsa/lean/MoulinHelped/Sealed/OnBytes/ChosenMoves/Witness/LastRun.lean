import MoulinHelped.Sealed.OnBytes.ChosenMoves.Witness.StoresTop
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Witness.LastStatement
/-! # The path to the last reply of the move -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Making.Seen
open Classical Finset Common Common.Threshold MoulinMajority Shared.Games Moulin.Proof
open Function hiding eval
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinHelped.Sessions (types Mac Memory Need Out Batch Phase hear send)
open MoulinHelped.ByteMove.Hand (Tri Sit tK tH Kind zeros commonOf privateOf listOf handOf sumOf Plain keyTask handTask)
open MoulinHelped.Linking (passAt)
open Moulin.Proof.Box (Ora X)
open Moulin.Engine (nth)
open MoulinHelped.ByteMove.Hand (Sc lvl lvl_out)

theorem last_step {S : Sc} {v key} (ok : Plot S v) (ht : S.t = tH key) {j : Sit} (hj : j ∈ Tri.members 1) {a : (x : Wish Tri) → x.Ans} {T} (q : Quiet S.g T j a) {N} {d : Desk Tri} (h : Desked S v 1 N 9 j d) :
    let y := eval a (d.step j W (.inr (.feed 1 (.reply (replyTo S.t (S.B 8) 8 j)))))
    y.1.word = .octets [1] ∧ y.1.mark = some (S.t, ridAt S.t, 8) ∧ y.1.trusts = none := by
  obtain ⟨x, hx, h₁, h₂, h₃, h₄, h₅, h₆, h₇, -, h₉⟩ := h.seat 8 rfl
  have mr : j ∈ S.t.receivers := ht ▸ hj
  have ms : j ∈ seats S.t := by rw [ht, show seats (tH key) = univ from all_seats _]; exact mem_univ _
  have form := formPart _ ok.kind
  obtain ⟨len, hd, hr, pr⟩ := h₉ (by decide)
  obtain ⟨bt, wt, le, f₁, f₂, f₃⟩ := hd.shows
  have dp : x.proc.depth = 8 := by simp only [Proc.depth, bt, if_true, len]
  obtain ⟨list, own, rd, l₀⟩ := form.later x (S.B 8) 8 j ms h₁ hr dp (by decide) (by rw [ht]; exact (by decide : 8 < 9)) le
  obtain ⟨fit, -⟩ := form.fits (S.B 8) 8
  have pa : MoulinHelped.Linking.passAt S.t = 3 := by rw [ht]; rfl
  have nd : ¬ Departs j S.t := fun u => u.2 mr
  rw [handAt, if_neg fun u => nd u.1] at rd
  rw [Holds, if_neg (by omega), if_neg fun u => nd u.1, pa] at hd
  obtain ⟨b, s, k, live, -, ph, fl, e, -, fo⟩ := hd
  obtain ⟨z, ez⟩ := ok.ends key ht j mr
  cases e.symm.trans ez
  rw [pa] at fl
  have hear' := eval_hear (fun u => eval a (x.needs j W 0 u)) S.t true b (r := gotAt S.t (S.B 8) 8) (handed := handOf S.t (F S.t 8) (S.B 8) j) (tags := 0) fl.wait fl.head _ rfl nofun fun i u => by
    rw [fl.party] at u
    obtain ⟨y, y₁, y₂, y₃⟩ := echo_of (n := 8) ok.ok.slots (by have := fo.1; unfold MoulinHelped.Linking.Fields at this; rwa [fl.len] at this) (mem_of_mem_erase u)
    obtain ⟨hi, w, sv, v₁, v₂⟩ := form.said (faceOf x.proc.memory 0) (S.B 8) i y j ms f₁ (by rw [f₂, ht]; exact (by decide : 8 < 9)) f₃ (ne_of_mem_erase u) (f₂ ▸ y₁) y₂
    rw [f₂, ← fit.2.1] at sv
    cases y <;> cases y₃
    all_goals exact (congrArg (fun e => a (.old x.ring (.check i 0 e 0))) sv).trans (q.check _ _ _ _ (pr i hi) v₁ v₂)
  have tk : eval a (x.take j W [] (eval a (x.reads j W (.reply (replyTo S.t (S.B 8) 8 j))))) = some (.octets [1], { x with proc.live := false }, none) := by
    rw [rd, eval_pure]
    unfold Seat.take; dsimp only
    rw [if_neg (by rw [h₁, ht]; exact Bool.false_ne_true), if_pos ⟨h₂ (.inr mr), wt _ rfl⟩, Seat.reply, eval_bind, eval_old, q.part, if_neg (not_not.2 l₀)]
    dsimp only
    rw [if_neg (by omega), h₃]
    simp only [show ¬ 8 ≤ 1 by decide, if_false, Option.elim_some]
    rw [eval_bind, eval_old, q.due, if_neg (by simp), eval_bind, eval_old, q.view, if_neg fun u => by rw [h₁, ht] at u; exact Bool.false_ne_true u.1]
    simp only [pure_bind, eval_bind, eval_via, replied, ph, h₁]
    erw [hear']
    simp only [if_neg nd, onward, asking, eval_bind, eval_via, eval_pure, send, Seat.ends, confirmed, update_self, h₁, h₃]
    rfl
  simp only [Desk.step, Desk.give, Option.mem_def.1 hx, Option.elim, eval_bind, h.armed, tk, eval_pure]
  exact ⟨rfl, (if_neg (show ¬ x.proc.depth = 0 by omega)).trans (by rw [h₁, h₄, hr]), trivial⟩
theorem confirms : Confirms := by
  obtain ⟨S, S', ok, ok', t₁, t₂, home, g₂, T₂, k₂, s₁, s₂⟩ := plots formPart
  obtain ⟨f, tb⟩ := tablePart S.g S.T (t₁ ▸ ok.ok.plain)
  obtain ⟨l₁, h₁⟩ := whole ok (formPart _ ok.kind) 0 fun _ => .open 0 (encode (partsOf tK)) 0 0 none (roster 0) (roster 1)
  obtain ⟨l₂, h₂⟩ := whole ok' (formPart _ ok'.kind) 1 fun j => .open 1 (encode (partsOf (tH S.key))) 0 0 (if j ∈ Tri.members 0 then none else some S.key) (roster 0) (roster 1)
  let j₀ : Sit := ⟨0, by decide⟩; let j₁ : Sit := ⟨3, by decide⟩
  have a₁ : seats S.t = Tri.members 0 := t₁ ▸ MoulinHelped.ByteMove.Hand.Script.Kind.act rfl
  have a₂ : seats S'.t = univ := t₂ ▸ all_seats _
  have ne : one ≠ 0 := fun e => by have := congrFun e 0; revert this; decide
  have other (j : Sit) : j ∉ Tri.members 0 ↔ j ∈ Tri.members 1 := by revert j; decide
  let m : Mac := 0
  obtain ⟨a, q, mem, st⟩ := tb m
  let x₁ : Bid := .feed 1 (.reply (replyTo S'.t (S'.B 8) 8 j₁))
  refine ⟨Tri, site, kem, tableAt S.g f m, l₁ ++ l₂ ++ [(j₁, x₁)], S.key, 1, one, MoulinHelped.Witness.trio_ok 2, fun _ _ => (List.length_append ..).trans (by rw [List.length_ofFn, List.length_replicate]),
    even_codes.1, even_codes.2, MoulinHelped.ByteMove.Wit.plain_fail, by rw [home]; decide, _, mem _, ?_⟩
  let M (t : Task Tri) (r : Dig) := t = tK ∧ r = 0 ∨ t = tH S.key ∧ r = one
  have z₁ := h₁ _ a S.T start M st q (fun j u i h out => by rw [t₁]; exact (q j).make (a₁ ▸ u) ..) (.inl (by rw [t₁]; exact ⟨rfl, rfl⟩))
    ⟨by rw [t₁]; nofun, fun j u d _ => by
      rw [t₁]
      refine ⟨_, ⟨fun _ => none, ∅⟩, .make (a₁ ▸ u), ?_, rfl⟩
      rw [Desk.holds, (formPart tK (.inl rfl)).shape]; exact if_pos rfl⟩
    ⟨⟨fun _ h => (nomatch h), fun _ => rfl, fun _ => rfl, fun _ _ h => (nomatch h), fun _ _ h => (nomatch h), fun _ _ _ h => (nomatch h), fun _ => rfl⟩, fun j u => by
      rw [level_none, if_pos u, Nat.zero_min]; exact ⟨rfl, fun _ _ => rfl, nofun, ⟨fun _ => none, ∅⟩, rfl⟩, fun _ _ => rfl, fun _ => id,
      fun l _ _ _ _ _ _ e => (by cases l <;> cases e), fun _ _ _ _ _ h => (nomatch h), fun _ => ⟨fun _ => List.nodup_nil, fun _ h => (nomatch h), fun _ _ => rfl⟩,
      fun ⟨j, h⟩ => (by rw [level_none] at h; split_ifs at h <;> omega), fun ⟨j, h⟩ => (by rw [level_none] at h; split_ifs at h <;> omega), fun j k h => (by rw [level_none] at h; split_ifs at h <;> omega)⟩
  generalize hc : after (tableAt S.g f m) l₁ start = c at z₁
  have lv (j) (u : j ∈ Tri.members 0) : level S 32 ∅ j = 32 := by rw [level_none, a₁, if_pos u, t₁]; rfl
  have held (j) (u : j ∈ Tri.members 0) : ∃ κ, (c.state j).1.1.2.named = [(zeros 64, S.key, S.v j, κ)] := by
    obtain ⟨κ, w⟩ := (z₁.desk j (a₁ ▸ u)).named
    rw [lv j u, if_pos (by rw [t₁, s₁]; decide)] at w
    exact ⟨κ, w⟩
  have key₁ : Named (seen c).events S.key := z₁.stored ⟨j₀, by rw [lv _ (by decide), t₁, s₁]; decide⟩
  have z₂ := h₂ _ a S.T c M st (g₂ ▸ q) (fun j _ i h out => by rw [t₂, T₂]; exact ((q j).move ..).trans (by split_ifs <;> rfl)) (.inr (by rw [t₂]; exact ⟨rfl, rfl⟩))
    ⟨by rw [t₂]; rintro _ ⟨⟩; exact key₁, fun j _ d e => by
      rw [t₂, Desk.holds, (formPart _ (t₂ ▸ ok'.kind)).shape]
      by_cases u : j ∈ Tri.members 0
      · obtain ⟨κ, w⟩ := held j u
        have w : d.named.lookup (zeros 64) = some (S.key, S.v j, κ) := by rw [e, w]; exact List.lookup_cons_self
        beta_reduce
        rw [if_pos u, if_pos u]
        refine ⟨_, ⟨κ, Tri.members 1⟩, .hand _ _ u home w, (if_pos rfl).trans ((if_pos u).trans ?_), rfl⟩
        show (d.named.lookup (zeros 64)).bind _ = _
        rw [w]; exact if_pos rfl
      · beta_reduce
        rw [if_neg u, if_neg u]
        exact ⟨_, ⟨fun _ => none, Tri.members 1⟩, .join _ ((other j).1 u) home, (if_pos rfl).trans (if_neg u), rfl⟩⟩
    ⟨z₁.clear, fun j u => by
      rw [level_none, if_pos u, Nat.zero_min]
      refine ⟨?_, fun r w => ?_, nofun, ⟨fun _ => none, ∅⟩, (List.append_nil _).symm⟩ <;> by_cases x : j ∈ seats S.t
      exacts [(z₁.desk j x).armed, by rw [z₁.rest j x]; rfl, (z₁.desk j x).free r (.inl (by omega)), by rw [z₁.rest j x]; rfl], fun _ _ => rfl, fun _ => id, z₁.trusted, z₁.marks,
      fun j => ⟨(z₁.line j).1, fun k h => (by rw [t₂, (z₁.line j).2.2 _ (by rw [t₁]; exact ne)] at h; cases h), fun _ _ => rfl⟩,
      fun ⟨j, h⟩ => (by rw [level_none] at h; split_ifs at h <;> omega), fun ⟨j, h⟩ => (by rw [level_none] at h; split_ifs at h <;> omega), fun j k h => (by rw [level_none] at h; split_ifs at h <;> omega)⟩
  rw [show (eval (tableAt S.g f m) ((sending kem (l₁ ++ l₂ ++ [(j₁, x₁)])).serve rule.answer start)).2 = after (tableAt S.g f m) [(j₁, x₁)] (after (tableAt S.g f m) l₂ c) from
    (after_append ..).trans (by rw [after_append, hc]), after_cons]
  generalize after (tableAt S.g f m) l₂ c = c₀ at z₂ ⊢
  have dk := z₂.desk j₁ (a₂ ▸ mem_univ _)
  have lv' (j) (u : j ∈ Tri.members 1) : level S' 32 ∅ j = 9 := by rw [level_none, a₂, if_pos (mem_univ _), t₂, show takesOf (tH S.key) j = 8 from if_neg ((other j).2 u)]; rfl
  rw [lv' j₁ (by decide)] at dk
  obtain ⟨u, w, e, cl⟩ := st c₀ j₁ _ _ z₂.clear (.feed 1 (replyTo S'.t (S'.B 8) 8 j₁))
  have ls := last_step ok' t₂ (by decide : j₁ ∈ Tri.members 1) (g₂ ▸ q j₁) dk
  dsimp only [x₁] at ls ⊢
  rw [e]
  generalize eval (a j₁) (Desk.step j₁ W _ (Sum.inr (Order.feed 1 _))) = z at ls cl ⊢
  obtain ⟨wd, mk, tr⟩ := ls
  rw [t₂] at mk
  let L : Log (layered W) := (seen c₀).add (.step j₁ 0 (.inr (.copy 0 0)) z.1 [])
  show Stored L _ ∧ Budget L ∧ Capped L ∧ _
  have ran {t rid} (v : Ran L t rid) : M t rid := by
    obtain ⟨_, _, _, _, _, _, m, e⟩ := v
    rcases List.mem_cons.1 m with v | v
    · cases v; rw [mk] at e; cases e; exact .inr ⟨rfl, rfl⟩
    · exact (z₂.marks _ _ _ _ _ v).2 _ e
  have one' (P : Dig → Prop) (x) (h : ∀ y, P y → y = x) : {y | P y}.ncard ≤ 1 := (Set.ncard_le_ncard (t := {x}) h).trans (Set.ncard_singleton x).le
  refine ⟨let ⟨i, r, x, y, n, u, v, _⟩ := key₁; ⟨i, r, x, y, n, .tail _ (z₂.kept u), v⟩, fun t rid v => ⟨j₀, ?_, fun u => ?_, ?_⟩,
    ⟨⟨one' _ 0 fun y ⟨_, v⟩ => (ran v).elim (·.2) (nomatch ·.1), one' _ one fun y ⟨_, _, _, v⟩ => (ran v).elim (nomatch ·.1) (·.2)⟩,
      fun _ _ _ _ _ _ v => (List.mem_cons.1 v).elim (fun u => by cases u) (fun v => by cases (z₂.marks _ _ _ _ _ v).1), trusted_add z₂.trusted _ _ fun t m => by rw [tr] at m; cases m⟩,
    fun ⟨i, _, x, u, y, v, _, w⟩ => w ((cl.made i x u).trans (cl.made i y v).symm), fun ⟨i, _, x, u, y, v, e, w⟩ => w ((cl.tops i x u).trans ((congrArg topOf e).trans (cl.tops i y v).symm)),
    j₁, by decide, 1, _, z.1, .head _, wd, by rw [mk, home]; rfl, fun j k hk => ?_⟩
  · rcases ran v with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> exact mem_union_left _ (show j₀ ∈ Tri.members 0 by decide)
  · obtain ⟨e, u, w⟩ := List.mem_map.1 (show Event.corrupt j₀ ∈ (seen c₀).events by simpa [L, Log.Corrupt, Log.add] using u)
    obtain ⟨e', u', rfl⟩ := List.mem_map.1 u
    cases e' with
    | step => cases w
    | corrupt => cases w; exact z₂.clear.clean _ u'
  · rw [ages_add _ _ _ _ _ _ (k := some 8) mk, if_neg fun u => absurd u.1 (by decide)]; exact (z₂.line _).1 _
  · obtain ⟨run, x, y, n, u, v⟩ := z₂.took j k (by rw [level_none, if_pos (a₂ ▸ mem_univ j), t₂]; unfold takesOf; dsimp only; split_ifs <;> omega)
    rw [t₂] at v
    exact ⟨run, x, y, n, .tail _ u, by rw [v, home]; rfl⟩
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Making.Seen
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Making
theorem confirms : Confirms := Seen.confirms
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Making
