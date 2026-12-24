import MoulinUnaided.Refused.Plain.Statement
import MoulinUnaided.Proof.Active.Played
import MoulinUnaided.Refused.Engine.Mono
import Common.Threshold.Refused.Proof.Paired
/-! # The win with no level is covered, and a path separates it from level 2 -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.Plain
open Common Common.Threshold Common.Channels Common.Threshold.Refused.Proof Moulin Finset Classical
theorem won_paired {O : Type} {R : O → Type} {S : Scheme τ O R} (card : ∀ p i, S.card p i = i) (Q P f g) :
    Paired (· → ·) (won P f g) ((capped S Q).unanswered 4 f g) := by
  simp only [won, Model.unanswered, Model.forged, Model.valid, LawfulMonad.bind_assoc, pure_bind]
  refine .right _ fun _ => .ret fun ⟨ok, ⟨born, few, stays⟩, new, _⟩ => ?_
  generalize g.log = w at *
  have party {c P} : w.Party c P ↔ P c := ⟨fun ⟨i, e, p⟩ => (card _ i).symm.trans e ▸ p, fun p => ⟨c, card _ c, p⟩⟩
  have hon {h c} : (capped S Q).Honest w h c ↔ ¬ w.Corrupt c := by
    rw [Model.Honest, party, party]; exact ⟨fun q c => q.2 ⟨c, fun m => m.1⟩, fun q => ⟨trivial, fun c => q c.1⟩⟩
  have enough {P : ℕ → Prop} (e : (capped S Q).Enough w f.origin P) : ∃ c, P c := by_contra fun q =>
    absurd (le_trans e (card_le_card fun c m => mem_filter.2 ⟨(mem_filter.1 m).1,
      (mem_filter.1 m).2.elim (fun p => (q ⟨c, p⟩).elim) fun b => not_not.1 (mt hon.2 b)⟩)) (not_le.2 few)
  have no {h' c} (e : h' = f.origin) : ¬ (capped S Q).Agreed w (strictAt 4) h' c := fun ⟨aux, a⟩ => by
    subst e
    obtain ⟨i, p⟩ := enough a
    obtain ⟨n, p⟩ := party.1 p
    exact stays _ _ _ _ p
  refine ⟨⟨ok, born, fun h' r => ?_⟩, fun h' l => ?_⟩
  · obtain rfl : h' = f.origin := by
      induction r with
      | first => rfl
      | next _ a ih => exact absurd a (no ih)
    have this (j : DecidablePred _) : #(@filter _ (fun c => ¬ (capped S Q).Honest w f.origin c) j f.origin.com.parties) < f.origin.com.T := by
      convert few using 3; rw [hon, not_not]
    exact ⟨this _, Nat.le_sub_one_of_lt (this _)⟩
  · obtain rfl : h' = f.origin := by
      induction l with
      | first => rfl
      | next _ a _ _ ih => exact absurd a (no ih)
    exact fun ⟨r, e, x, y, _⟩ => let ⟨c, m, o, n⟩ := new r e.1 e.2 (enough x); n (y c m (hon.2 o))
theorem covered : Covered := fun Q Z C R T L n K₀ X κ σ _ party F₀ Ψ A P => by
  have a : Active.chance party F₀ Ψ (won P) A ≤ Active.forgery party F₀ Ψ A := by
    unfold Active.forgery Active.chance Active.game
    exact Crossed.chance_mono _ _ _ _ ((readGame_paired (τ := τ) _ _ (fun _ _ => won_paired (fun _ _ => rfl) _ _ _ _) _).via _) _
  refine ⟨a, a.trans ?_⟩
  unfold Active.forgery Active.Refused.forgery Active.chance Active.game
  exact Crossed.chance_mono _ _ _ _ ((readGame_paired (τ := τ) _ _ (fun _ _ => unanswered_paired _ _ _ _) _).via _) _
end MoulinUnaided.Plain

namespace MoulinUnaided.OneKey.Played
open Common Common.Threshold Common.Channels Moulin Finset Classical Function MoulinUnaided.Joined MoulinUnaided.Played Middle
open Moulin.Engine (Crs)
open EngineWire.Played (Plays top session nonces trimmed)
open IdealSigner (Oracle)
open _root_.MoulinUnaided.Keyed (Fine sig)
open MoulinUnaided.Witness (One table sig0 accepts_table)
open _root_.MoulinUnaided.Joined.Path (two two_zero upto Tried bump)
open MoulinUnaided.Plain (won asking halfway)
attribute [local irreducible] layout handed Engine.crs EngineWire.matrix Common.each session
variable {T : Tools G₃} {σ : Streams T} {s g : ℕ → Fetched} {me : Fetched} {x : Draw} {X : Batch} {old sid : ℕ} {b : Prep} {msg : Bytes} {p}
theorem can_ask (F : Fine σ.tab x.A x.s msg p) (ne : sid ≠ old) (K : Keyed s me x) (Y : Tried g X) {u : Rest T} (hl : u.2.1 sid 0) {c : Cfg T} {N l H notes}
    (hn : b.named sid = some (bat x old, N)) (hd : b.drawn sid = some g) (hf : ∀ i, (i, sid, false) ∉ b.fetched) (ok : σ.ok' ((sid, bat x old), 0, 1))
    (B : Both old l H 16) (h1 : H 1 = []) (A : At (cmd x old sid msg) u c (upto 1) notes (two (held old s x 0) (held old s x 1)) l b) :
    Gets σ (do
    let (_, _, v) ← round 1 (.inl (.other (.batch sid old {0, 1} .small))) (fun _ => .none) 0
    let y := In.loaded (v .load) (v .dw)
    let (e, _) ← vow 1 y (Place.at ⟨sid, .batch old ⟨keyOn x, com⟩ {0, 1} .small, none, [y]⟩, []) 0
    both 1 .go e
    let _ ← need (padOf (← go 0 2 (.inl (.sign (request (keyOn x) sid msg))) .none).2)
    pure (keyOn x) : Net T Key) c fun k c' => k = keyOn x ∧ Told (cmd x old sid msg) c'.log (update (upto 2) 0 3) ((0, 2, .release []) :: notes) := by
  have one := one (x := x) (old := old) (sid := sid) msg
  have fits (a L) : Fits σ ⟨sid, bat x old, a, L⟩ := ⟨.inl rfl, .inl rfl, ok⟩
  have out2 {M : Type} [AddCommGroup M] (a L) (y : M) : part2 (Place.at ⟨sid, bat x old, a, L⟩).2 y = 0 :=
    congrArg List.sum (if_neg (show 2 ∉ ({0, 1} : Finset ℕ) by decide))
  refine (can_round (v₂ := 0) A one (.inl ⟨rfl, rfl⟩) (by exact trivial) (fits _ _) (by simp [level, ne]) B (out2 _ _ _).symm
    (b₀ msg F (N := N) ne (by simp [Prep.may, hn, hf, Task.S]) hd)
    (b₀ msg F (N := N) (g := g) ne (by simp [Prep.may, Prep.give, hn, hf, Task.S]) (by simp [Prep.give]))).then ?_
  rintro _ c ⟨rfl, l, B, A, -⟩
  rw [out2, add_zero, first_0, first_1, (K.wide 0 (by omega)).2, (K.wide 1 le_rfl).2]
  generalize e : (g 0).batch.first _ _ + (g 1).batch.first _ _ = d
  have hD : d .load = x.M - X.M := by
    simp only [← e, BatchShare.first, Pi.add_apply, Field.of_self, Field.of_ne (show Field.load ≠ .dw by decide), add_zero]
    rw [← add_sub_add_comm, ← add_smul, weights Fp, one_smul, Y.load]
  dsimp only
  generalize d .load = D at hD
  generalize d .dw = dw
  refine (can_vow A one rfl (fits _ _) (by simp [level, ne]) rfl B h1 (by
    rw [out2, add_zero, ← BatchShare.check_add, BatchShare.check, Prod.snd_add, Prod.fst_add, Y.rows]
    refine (Batch.check_total X Size.small.row D).trans (sum_eq_zero fun j _ => ?_)
    have := keyError_true x.s x.M.2.1 D j
    rw [← K.key, hD, sub_sub_cancel] at this
    rw [hD, this, mul_zero]) (b₁ D dw) (b₁ D dw) (b₂ _) (b₂ _)).then ?_
  rintro ⟨e, _⟩ c ⟨l, H, R, -, -, A⟩
  refine (can_end A one rfl R (fun _ => b₃ D dw) fun _ => b₃ D dw).then ?_
  rintro _ c ⟨l, B, A⟩
  obtain ⟨s₀, -⟩ := emit_send (n := 2) (l := (l 0).after 0 2 .none (.follow 1 : Act rounds Val Moulin.F)) (e := .none) (p := spot D dw msg x old sid []) (.inl rfl) (fits _ _)
    ((B.mono (show 16 + 1 + 1 ≤ 25 by decide)) 0 (.inl rfl)).2 (by simp [level, ne, spot]) (Field.W.of ((tr g x old 0).openW ((bat x old).first 0) (dw 0)))
  refine (can_go (by decide) A one (.inl ⟨rfl, rfl, rfl⟩) (by exact hl) (.ret _ _) (by rw [two_zero]; exact o₀ D dw msg F)
    (all_two (r := (.none, _)) (.ret _ _) s₀)).then ?_
  rintro _ c₁ ⟨rfl, -, A⟩
  exact .need rfl (.pure ⟨rfl, A.told⟩)
def Mid (old : ℕ) (f : ℕ → Fetched) (x : Draw) (st : ℕ → (Wired T).State) (N : T.suite.Net) : Prop := Tame N ∧ ∃ l H, Both old l H 16 ∧ H 1 = [] ∧
  ∀ i, (st i).1.1 = two (held old f x 0) (held old f x 1) i ∧ (st i).2 = l i ∧ ∀ n < upto 1 i, n ∈ (st i).1.2
theorem keys {c : Cfg T} {u live coins N} (F : Fine σ.tab x.A x.s msg p) (told : ∀ cmd, Told cmd c.log (upto 0) []) (st : c.state = fun _ => ((.init, ∅), .init _))
    (sh : c.shared = ((u, (b, live), coins), .init _, ())) (K : Keyed s me x) (hn : b.named old = some (.keygen com, N)) (hd : b.drawn old = some s)
    (hf : b.fetched = ∅) (ok : σ.ok' ((old, .keygen com), 0, 1)) : Gets σ (keygen old me) c fun key c' => key = keyOn x ∧
      (∀ sid msg, Told (cmd x old sid msg) c'.log (upto 1) [(1, 0, .key key), (0, 0, .key key)]) ∧ Mid old s x c'.state c'.shared.2.1 ∧
      c'.shared.1 = (u, ((b.give 0 old false s).give 1 old false s, live), coins) := by
  refine (can_keygen (u := (u, live, coins)) F K (one (x := x) (old := old) (sid := 0) []) rfl hn hd hf ok
    ⟨told _, fun i => by rw [st]; exact ⟨rfl, rfl, fun n h => by simp [upto] at h⟩, by rw [sh], by rw [sh]; exact ⟨nofun, rfl⟩⟩).mono ?_
  rintro _ c ⟨rfl, l, H, B, h1, A⟩
  refine ⟨rfl, fun sid msg => ⟨A.told.corrupt, fun i n t => (A.told.started i n t).trans (and_congr_right fun h => ?_), A.told.noted⟩,
    ⟨A.tame, l, H, B, h1, A.state⟩, A.shared⟩
  obtain rfl : n = 0 := by unfold upto at h; split_ifs at h <;> omega
  rfl
abbrev halved (T : Tools G₃) : Goal (opened caps T limits 4).onBoard (Forgery τ) := won fun w f => (M₃ T).Trivial w w.Answered true f.origin f.msg 2
theorem halved_at {w : Plain T} (e : σ.tab = table) (W : Told' (cmd x old sid msg) w (update (upto 2) 0 3)
    [(0, 2, .release []), (1, 0, .key (keyOn x)), (0, 0, .key (keyOn x))]) : Inner σ (logged (halved T) ⟨hold x, msg, sig0 0⟩ w) True := by
  have ans {c r} : w.Answered c r ↔ c = 0 ∧ r = request (keyOn x) sid msg := by
    refine ⟨fun ⟨y, q⟩ => ?_, fun ⟨e, e'⟩ => ⟨[], party.2 ⟨2, (W.started ..).2 ⟨by subst e; decide, e' ▸ rfl⟩, (W.noted ..).2 (by simp [e])⟩⟩⟩
    obtain ⟨n, st, nt⟩ := party.1 q
    obtain ⟨rfl, rfl, -⟩ : c = 0 ∧ n = 2 ∧ y = [] := by simpa using (W.noted ..).1 nt
    exact ⟨rfl, Command.sign.inj ((W.started ..).1 st).2⟩
  refine Inner.bind (verifies (e ▸ (Hop.eval_bind table (call (Oracle.expandA _)) _).mpr (accepts_table msg table (call <| Oracle.hash ·) (fun _ => rfl) _ 0)))
    (.true ⟨trivial, ⟨(protects W (by decide) (by simp) true).1, not_le.1 (few fun c q => (W.corrupt c).1 q), fun i n c a q => ?_⟩, fun r _ _ ⟨c, q⟩ => ?_,
      request (keyOn x) sid msg, ⟨rfl, rfl⟩, le_trans (by decide : 2 ≤ #({0, 2} : Finset ℕ)) (card_le_card fun c m => mem_filter.2 ?_)⟩)
  · have := ((W.started ..).1 q).2; rcases n with _ | _ | _ | n <;> cases this
  · obtain ⟨-, rfl⟩ := ans.1 q
    exact ⟨1, by simp [request], fun q => by simpa using (W.corrupt 1).1 q, fun q => by simpa using (ans.1 q).1⟩
  · rcases mem_insert.1 m with rfl | m
    · exact ⟨(by decide : 0 ∈ ({0, 1, 2} : Finset ℕ)), .inl (ans.2 ⟨rfl, rfl⟩)⟩
    · obtain rfl := mem_singleton.1 m
      exact ⟨(by decide : 2 ∈ ({0, 1, 2} : Finset ℕ)), .inr fun q => q.2 (party.2 ⟨(W.corrupt 2).2 rfl, fun m => m.1⟩)⟩
theorem half_path (hP : Plays) {num} (codes : Codes T num) {p str} (F : Fine table 0 0 msg p) (values : Values str 0) (O : Origin str) :
    Reaches table (logged (halved T)).onWire (halfway T num msg) := by
  intro g fl
  obtain ⟨Idle, i₀, plays⟩ := hP G₃ (rest caps trio {2} 256).face T.engine T.wider (rules 4) limits str
  have old_eq : made.old ∪ made.new = univ := (union_self _).trans on_eq
  obtain ⟨a, out, e, w, d, _, -, val, -, hold₁, i₁, len, seeded, walk⟩ := plays g (· = first) .init ∅ 0 made 14 _ (setup_ok trio_ok) made_ok i₀ id
    (fun _ => ⟨by decide, by decide⟩) (show 0 + _ ≤ 4 by rw [old_eq, bad_eq]; decide) rfl (rules_ok 4 _ made_ok) (Joined.Witness.programs made_ok).1
    (fun i hi j hj l => by obtain ⟨rfl, rfl⟩ := both_pair hi hj l; rfl) values.1
  replace len : w.2.2.1.runs.length = 2 := len.trans (show 0 + _ = 2 by rw [old_eq, bad_eq]; decide)
  obtain ⟨name, odd⟩ := codes (made, nonces made 0) 1 d
  generalize e₀ : num (made, nonces made 0) 1 d = old at name odd
  refine ⟨old, name, fun ok ok' ok₁ ok₂ ok₃ => ?_⟩
  let σ : Streams T := ⟨table, g, ok, fl, ok'⟩
  obtain ⟨f, hf, x₀, K⟩ := val e hold₁ ⟨old, keyOf 0 0, 0, 0⟩ 0
  let x : Draw := ⟨x₀, 0, 0⟩
  have nm : Prep.empty.name caps (· ∈ ({2} : Finset ℕ)) old gen N₀ = { Prep.empty with named := update Prep.empty.named old (some (gen, N₀)), count := (1, 0, 0) } :=
    if_pos ⟨rfl, fit, by decide⟩
  have opens : Gets σ (opening T num) (start T str) fun r c => r = (keyOn x, old, str) ∧ ∃ b live, (∀ sid msg, Told (cmd x old sid msg) c.log (upto 1)
      [(1, 0, .key (keyOn x)), (0, 0, .key (keyOn x))]) ∧ Mid old f x c.state c.shared.2.1 ∧ c.shared.1 = ((str, w), (b, live), []) ∧ b.count = (1, 0, 0) ∧
      ∀ sid ≠ old, b.named sid = none ∧ ∀ i, (i, sid, false) ∉ b.fetched := by
    refine Gets.then (P := fun a c => str = a ∧ start T str = c)
      ((can_resource (r := str) (z' := (start T str).shared) (.ret _ _)).mono fun _ _ q => ⟨_, q.1, rfl, q.2.symm⟩) ?_
    rintro _ _ ⟨rfl, rfl⟩
    refine (can_session (σ := σ) (ok := (· = first)) (fun _ q => q ▸ ok₁) (walk (fun d => ⟨num (made, nonces made 0) 1 d, keyOf 0 0, 0, 0⟩) () []) (c := start T str) rfl
      (by rw [hold₁.1, e₀]; erw [task_made]; exact ⟨rfl, by rw [nm]; simp⟩) (e₀ ▸ hf)).lift.then ?_
    rintro _ _ ⟨rfl, rfl⟩
    refine .need rfl ?_
    simp only [e₀, hold₁.1, show (Engine.scene (rules 4) str made).t = made from rfl, task_made, nm,
      if_pos (show (2 : Fin 3) ∈ (made.old ∪ made.new) ∩ G₃.C by rw [old_eq, bad_eq]; decide),
      show trimmed made 2 (a 2) = a 2 from if_pos (show 2 ∈ G₃.on 0 from on_eq.symm ▸ mem_univ _)]
    refine (keys (x := x) (N := N₀) F (fun _ => ⟨funext fun i => by simp [Log.Corrupt, start], fun _ _ _ => by simp [Log.Started, start, upto],
      fun _ _ _ => by simp [Log.Noted, start]⟩) rfl rfl K (by simp) (by simp) rfl (ok₃ _ (.inl (by rw [first, ← name]; rfl)))).then ?_
    rintro _ c ⟨rfl, told, mid, sh⟩
    exact .pure ⟨rfl, _, _, told, mid, sh, rfl, fun sid ne => ⟨by simp [Prep.give, Prep.empty, ne], fun i => by simp [Prep.give, Prep.empty, ne]⟩⟩
  refine game_walk (σ := σ) O (Can.then (show Gets σ (asking T num msg) (start T str) fun k c => k = keyOn x ∧ ∃ sid, Told (cmd x old sid msg) c.log
    (update (upto 2) 0 3) [(0, 2, .release []), (1, 0, .key (keyOn x)), (0, 0, .key (keyOn x))] from opens.then ?_) ?_)
  swap
  · rintro _ c ⟨_, rfl, rfl, sid, told⟩
    refine (can_oracle _ c).then ?_; rintro _ _ ⟨rfl, rfl⟩
    refine (can_plain (p := digest (fun y => call (Oracle.hash y)) _ _) (fun _ _ => trivial) _).then ?_; rintro _ _ ⟨-, rfl⟩
    refine (can_oracle _ _).then ?_; rintro _ _ ⟨rfl, rfl⟩
    exact .pure (halved_at rfl told.plain)
  rintro _ c ⟨rfl, b, live, told, mid, sh, count, fresh⟩
  obtain ⟨a', out', e', w', d', _, said, val', -, hold₂, -, -, -, walk'⟩ := plays g ok w _ _ (loaded old) 8 _ (setup_ok trio_ok) (loaded_ok old) i₁
    (by simp) nofun (by rw [len, bad_eq]; show 2 + #((({0, 1} : Finset (Fin 3)) ∪ ∅) \ {2}) ≤ 4; decide) (by
      show Option.map _ (w.2.1.seeded (0, old % 2)) = _
      rw [odd, seeded 0 rfl]
      exact congrArg some (funext fun j => (ite_eq_right_iff.2 fun _ => (congrFun (nth_zero fun j => G₃.point j - 1) j).trans (congrFun O.2 j).symm))) (rules_ok 4 _ (loaded_ok old))
    (Joined.Witness.programs (loaded_ok old)).1 (fun i hi j hj l => by obtain ⟨rfl, rfl⟩ := both_pair hi hj l; exact ok₂) (values.2 old)
  rw [len, said rfl, ← hold₂.2.1] at walk'
  obtain ⟨-, even⟩ := codes (loaded old, nonces (loaded old) 2) 0 d'
  generalize e₁ : num (loaded old, nonces (loaded old) 2) 0 d' = sid at even
  have ne : sid ≠ old := by rintro rfl; omega
  obtain ⟨lv, G, hG, pub, X, Y⟩ := val' e' hold₂ x sid
  have nm' : b.name caps (· ∈ ({2} : Finset ℕ)) sid (bat x old) N₀ = { b with named := update b.named sid (some (bat x old, N₀)), count := (1, 0, 1) } := by
    rw [Prep.name]; simp only [count]
    exact if_pos ⟨(fresh sid ne).1, ⟨fit, (by decide : ({0, 1} : Finset ℕ) ⊆ {0, 1, 2}), le_rfl⟩, by decide⟩
  refine (can_session (σ := σ) (fun _ => id) (walk' (fun d => ⟨num (loaded old, nonces (loaded old) 2) 0 d, keyOn x, 0, 0⟩) () []) sh
    (by rw [hold₂.1, e₁]; erw [task_loaded]; exact ⟨(fresh sid ne).1, by rw [nm']; simp⟩) (e₁ ▸ hG)).lift.then ?_
  rintro _ _ ⟨rfl, rfl⟩
  refine .need rfl ?_
  simp only [e₁, hold₂.1, show (Engine.scene (rules 4) str (loaded old)).t = loaded old from rfl, task_loaded, nm']
  obtain ⟨t, l, H, B, h1, st⟩ := mid
  exact (can_ask (N := N₀) F ne K Y (u := (_, _, _)) (by dsimp only; rw [update_self]; exact lv) (update_self ..) (update_self ..) (by exact (fresh sid ne).2) (ok₃ _ (.inr rfl)) B h1
    ⟨by exact told sid msg, by exact st, rfl, by exact t⟩).mono fun _ _ q => ⟨q.1, sid, q.2⟩
end MoulinUnaided.OneKey.Played

namespace MoulinUnaided.Plain
open Common Common.Threshold Common.Channels OneKey.Played
theorem split (hF : EngineWire.Forgets) (hR : Readers) (hP : EngineWire.Played.Plays) : Split := fun T _ msg _ _ _ _ _ _ _ _ F₀ Ψ _ _ c ha hb hf =>
  Active.Played.active_pos hF hR F₀ Ψ ha hb hf (win' := halved T) (fun a w => by
    have A := Active.alike w
    have e (s : Finset ℕ) : (open Classical in s.filter w.Corrupt) = (open Classical in s.filter (Active.across w).Corrupt) := by ext; simp only [Finset.mem_filter, A.corrupt]
    simp only [Active.logged, OneKey.logged, onLog, won, via_bind, via_pure, Active.forget_inner, Kept, Unsigned, e, Log.Born, Model.Trivial, A.corrupt, A.started, A.noted, A.party, A.given, A.answered, A.enough, A.honest, A.echoed])
    (half_path hP c (fine0 msg) OneKey.Played.values origin0)
end MoulinUnaided.Plain
