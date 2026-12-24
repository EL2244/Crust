import MoulinUnaided.Requests.Many.Proof.Declared
import MoulinUnaided.Proof.Many.Cheap
import MoulinUnaided.Proof.Joined.Steps
import MoulinUnaided.Proof.Joined.Lazy
import MoulinUnaided.Proof.WireKeys.Streams
/-! # From requests with lists under many keys to the core -/
noncomputable section
namespace MoulinUnaided.Lists.Keys
open Common Common.Threshold Common.Channels Moulin Classical Function Many Finset
open IdealSigner (Oracle)
variable {G : ℕ} {Q : Caps} {bad : ℕ → Prop} {w : Config (lists G Q)} {u : Seen G Q} {r : Config (many G Q)} {C : Finset ℕ} {α : Type}
theorem party' {l : Log (lists G Q)} {c : ℕ} {P : ℕ → Prop} : l.Party c P ↔ P c := ⟨fun ⟨_, a, p⟩ => a ▸ p, fun p => ⟨c, rfl, p⟩⟩
/-- No attempt that was read for the message belongs to a batch on the line of the key. -/
def Unread (f : Forgery τ) (T : Opened) (r : Config (many G Q)) : Prop := r.log.Born f.origin ∧ ∀ sid k old h S z N, (sid, k, f.msg) ∈ T →
  r.shared.1.1.named sid = some (.batch old h S z, N) → (model G Q).Line r.log true f.origin h → ¬ (S ⊆ h.com.parties ∧ h.com.T ≤ S.card)
section
variable (H : Tie bad w u r)
include H
theorem Tie.enough {h} {P P' : ℕ → Prop} (p : ∀ c, P c → P' c) (e : (model G Q).Enough r.log h P) : (model' G Q).Enough w.log (raise h) P' :=
  le_trans e (card_le_card fun c a => by
    rw [@mem_filter _ _ (_)] at a ⊢
    refine ⟨a.1, a.2.imp (p c) ?_⟩
    simp only [Model.Honest, partyG, party', H.rcorrupt, H.corrupt, model, model', capped, Model.static, false_and]; exact id)
theorem Tie.moved {j k h c aux} (a : r.log.Started j k (.reshare h c aux)) :
    ∃ n, k = run n none ∧ w.log.Started j n (.reshare (raise h) (lift c) (.inl aux)) := by
  obtain ⟨n, ⟨e, c', st, p⟩ | ⟨_, _, _, _, _, _, -, -, p, -⟩⟩ := H.started _ _ _ a
  · unfold plain at p; split at p <;> cases p; exact ⟨n, e, st⟩
  · cases p
theorem Tie.line {h₀ h} (a : (model G Q).Line r.log true h₀ h) : (model' G Q).Line w.log true (raise h₀) (raise h) := by
  induction a with
  | first => exact .first
  | next _ a c p ih =>
    obtain ⟨aux, a⟩ := a
    obtain ⟨k, aux', st, nt⟩ := partyG.1 p
    obtain ⟨n, rfl, st'⟩ := H.moved st
    exact .next ih ⟨.inl aux, H.enough (fun c b => let ⟨_, b⟩ := partyG.1 b; let ⟨n, _, b⟩ := H.moved b; party'.2 ⟨n, b⟩) a⟩ c
      (party'.2 ⟨n, _, st', (H.keys ..).2 nt⟩)
theorem Tie.unread {f : Forgery τ'} (b : w.log.Born f.origin) (new : (model' G Q).New w.log w.log.Answered true 4 f) :
    Unread ⟨hold f.origin, f.msg, f.sig⟩ (complete u) r := by
  refine ⟨?_, fun sid k old h S z N ⟨ρ, S', e₁, e₂, ⟨j₀, m₀⟩, all⟩ nm line fit => ?_⟩
  · obtain ⟨i, m, b⟩ := b.resolve_left id
    obtain ⟨n, aux, st, nt⟩ := party'.1 b
    obtain ⟨c', c, st', p⟩ := H.begun i n (.inr ⟨_, nt⟩)
    cases H.once _ _ _ _ st st'
    cases aux <;> cases p
    exact .inr ⟨i, m, partyG.2 ⟨_, _, H.back _ _ _ _ st rfl, (H.keys ..).1 nt⟩⟩
  rw [H.log, H.corrupt] at m₀ all
  have took (j) (m : j ∈ honest bad S') : S' = ρ.task.S ∧ ∃ n, Took w.log r.shared.1.1.named j n ρ.order ρ.task := by
    have := all j m; rw [H.copy, Option.isSome_map] at this
    obtain ⟨x, this⟩ := Option.isSome_iff_exists.1 this
    exact ⟨(H.joint _ _ _ _ this).1, (H.joint _ _ _ _ this).2.1⟩
  obtain ⟨rfl, -, _, _, _, _, _, -, -, -, nm'⟩ := took j₀ m₀
  dsimp only at e₁ e₂; subst e₁
  have t : ρ.task = .batch old h S z := (Prod.mk.inj (Option.some.inj (nm'.symm.trans nm))).1
  have did (j) (m : j ∈ S) (hon : ¬ bad j) : w.log.Answered j ⟨raise h, S, f.msg, .inr (ρ.order.sid, ρ.order.list)⟩ := by
    obtain ⟨-, n, h', S', _, _, _, st, nt, t', -⟩ := took j (mem_filter.2 ⟨t ▸ m, hon⟩)
    cases t.symm.trans t'; exact ⟨_, party'.2 ⟨n, e₂ ▸ st, nt⟩⟩
  have hon {c} (a : (model' G Q).Honest w.log (raise h) c) : ¬ bad c := fun b => a.2 (party'.2 ⟨H.corrupt ▸ b, fun e => e.1⟩)
  refine new _ (H.line line) ⟨⟨raise h, S, f.msg, _⟩, ⟨rfl, rfl⟩, le_trans fit.2 (card_le_card fun c m => ?_), fun c m a => did c m (hon a),
    fun _ c _ ⟨y, a⟩ => ⟨?_, nofun⟩⟩
  · rw [@mem_filter _ _ (_)]; exact ⟨fit.1 m, or_iff_not_imp_right.2 fun a => did c m (hon (not_not.1 a))⟩
  · obtain ⟨n, st, nt⟩ := party'.1 a
    obtain ⟨q, st', m⟩ := H.signer _ _ _ nt
    cases H.once _ _ _ _ st st'; exact m
end
def first (C : Finset ℕ) : Seen G Q := ⟨⟨(), C.toList.map .corrupt⟩, fun _ _ => none, ∅, .init _⟩
theorem declares_serve (p : Prog (Move (lists G Q)) Move.Reply α) (u : Seen G Q) :
    Leaves (fun r => complete u ⊆ complete r.2) (p.serve listHost u) ∧ Declares (fun r => complete r.2) (p.serve listHost u) := by
  induction p generalizing u with
  | ret => exact ⟨.rfl, trivial⟩
  | draw d k ih => exact ⟨fun b => (ih b u).1, fun b => (ih b u).2⟩
  | ask x k ih => exact ⟨(grows x u).1.bind fun r a => (ih r.1 r.2).1.mono fun _ b => a.trans b, (grows x u).2.bind fun r => ih r.1 r.2⟩
theorem plays' (A : Adversary (lists G Q) α) : Sim (Then (· ∈ C)) ((model' G Q).play C A) ((model G Q).play C fun _ => (A (seen' C)).serve listHost (first C)) := by
  have e : (model' G Q).play C A = .draw (each G fun _ => Stock.key) fun s => (A (seen' C)).serve (model' G Q).answer
      ⟨⟨(), C.toList.map .corrupt⟩, fun _ => (.init, fun _ => none), (.empty, ⟨.ofFn s, 0⟩), .init _⟩ := by
    refine congrArg (Prog.draw _) (funext fun k => ?_)
    show Prog.serve _ _ _ = _
    unfold seen'; congr!
  rw [e, model, many_play, ← model]
  refine .draw _ fun s => ?_
  unfold Many.first
  rw [Prog.serve_serve]
  refine (Sim.serve (Rel := fun w (z : _ × _) => Tie (· ∈ C) w z.1 z.2) (fun x _ _ _ H => (move' H x).right fun _ _ t => .ret t) _
    (Prog.Calls.none _ 0) ?_).right fun _ _ t => .ret t
  have c {τ O R} {S : Scheme τ O R} {p} {C : Finset τ.Id} : (⟨p, C.toList.map .corrupt⟩ : Log S).Corrupt = (· ∈ C) := funext fun i => by simp [Log.Corrupt]
  exact ⟨rfl, c, c, fun _ => rfl, fun _ => rfl, rfl, ⟨fun _ _ _ => (ite_self _).symm, fun _ _ => rfl, fun _ _ => rfl, rfl, fun _ => rfl, fun _ => rfl⟩,
    rfl, rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ => .rfl, fun _ => ⟨nofun, nofun⟩, fun _ _ => nofun,
    fun _ _ _ h => (h rfl).elim, nofun, fun _ _ _ _ h => (h rfl).elim, nofun, nofun, by simp [Log.Started], by simp [Log.Started],
    by simp [Log.Noted], by simp [listed, Log.Started], by simp [Log.Started], by simp [Log.Noted], by simp [Log.Noted, Machine.init]⟩

/-! ## The guess of the key keeps the names and what was read -/
section
variable {g : ℕ}
def Grows (b b' : Prep) : Prop := ∀ o y, b.named o = some y → b'.named o = some y
theorem grows_name (b : Prep) (sid t N) : Grows b (b.nameUpTo G Q bad sid t N) ∧
    (b.named sid = none → ((b.nameUpTo G Q bad sid t N).named sid).isSome → (b.nameUpTo G Q bad sid t N).named sid = some (t, N)) := by
  rw [nameUpTo_eq]; split_ifs with e
  · exact ⟨fun o y a => (update_of_ne (fun d => nomatch (d ▸ e.1).symm.trans a) ..).trans a, fun _ _ => update_self ..⟩
  · exact ⟨fun _ _ => id, fun a c => by rw [a] at c; cases c⟩
theorem many_grows (x : Move (many G Q)) (u : Cfg G Q) : Leaves (fun a => Grows u.shared.1.1 a.2.shared.1.1) ((capped _ Q).answer x u) := by
  have refl : Grows u.shared.1.1 u.shared.1.1 := fun _ _ => id
  have fetch (bad c sid t new) (z : Prep × Keys) (h : Grows u.shared.1.1 z.1) :
      Leaves (fun a => Grows u.shared.1.1 a.2.1) (Prep.answer Q bad (Keys.draw bad) c (.fetch sid t new) z) := by
    obtain ⟨b, k⟩ := z
    cases c with
    | none => exact h
    | some i =>
      simp only [Prep.answer]
      cases b.may bad i sid t new; · exact h
      cases b.drawn sid; exacts [fun _ _ => h, h]
  rcases x with z | ⟨i, n, x⟩ | i | ⟨c, y⟩
  · exact fun _ => refl
  · by_cases h : Many.Guard u i n x
    swap; · rw [show (capped _ Q).answer (.step i n x) u = pure (none, u) from if_neg h]; exact refl
    rw [many_step rfl h]
    refine fun _ => Leaves.map _ (MoulinUnaided.Joined.leaves_serve (B := fun z : World Keys => Grows u.shared.1.1 z.1.1) (fun y z m a => ?_) _ (MoulinUnaided.Joined.noName i n x _) _ refl)
    rcases y with (y | _ | _) | y
    exacts [fun _ => a, (nomatch m), Leaves.map _ (fetch _ _ _ _ _ _ a), a]
  · rw [Model.answer, if_neg fun e => e.1]; exact refl
  · rw [Model.answer]; split_ifs
    swap; · exact refl
    rcases y with (_ | _) | y | y
    · exact (grows_name ..).1
    · exact Leaves.map _ (Leaves.map _ (fetch _ _ _ _ _ _ refl))
    · rcases c with _ | c
      · exact refl
      · rename_i h
        exact (congrArg (fun z : _ × World Keys => Grows u.shared.1.1 z.2.1.1) (if_pos (h c rfl))).mpr refl
    · exact refl
theorem names_kept (x : Move (many G Q)) (v : Cfg G Q) (z : Config (scheme Q)) (h : Grows z.shared.1.1 v.shared.1.1) :
    Leaves (fun a => Grows a.2.shared.1.1 a.1.2.shared.1.1) ((keyHost g x v).serve (MoulinUnaided.model Q).answer z) := by
  have hr (y) {z : Config (scheme Q)} (h : Grows z.shared.1.1 v.shared.1.1) :
      Leaves (fun a => Grows a.2.shared.1.1 a.1.2.shared.1.1) ((here y v).serve (MoulinUnaided.model Q).answer z) := by
    rw [serve_here]; exact Leaves.map _ ((many_grows y v).mono fun _ a o y b => a o y (h o y b))
  have ps (y) (e : ¬ MoulinUnaided.Joined.Move.names y) {b : Prep} {z : Config (scheme Q)} (h : Grows z.shared.1.1 b) :
      Leaves (fun a => Grows a.2.shared.1.1 b) ((MoulinUnaided.pass y).serve (MoulinUnaided.model Q).answer z) := by
    rw [Many.serve_pass]; exact (MoulinUnaided.Joined.answer_kept MoulinUnaided.Joined.noName e z).mono fun a k o y c => h o y (k.1.1 ▸ c)
  unfold keyHost
  split
  · split_ifs
    · rw [serve_seq]
      refine (hr _ h).bind fun a k => ?_
      split_ifs
      exacts [by rw [serve_seq]; exact (ps _ (by exact id) k).bind fun _ k => k, k]
    · rw [serve_seq]
      refine (ps _ (by exact id) h).bind fun a k => ?_
      rw [serve_seq]; exact (ps _ (by exact id) k).bind fun _ k => k
    · exact hr _ h
  · rename_i c sid t N
    rw [serve_seq, serve_here, bind_map_left]
    refine Leaves.bind (P := fun a => Grows v.shared.1.1 a.2.shared.1.1 ∧ (v.shared.1.1.named sid = none → (a.2.shared.1.1.named sid).isSome →
      a.2.shared.1.1.named sid = some (t, N))) ?_ fun a k => ?_
    · rw [Model.answer]; split_ifs
      exacts [grows_name .., ⟨fun _ _ => id, fun a c => by rw [a] at c; cases c⟩]
    have old : Grows z.shared.1.1 a.2.shared.1.1 := fun o y b => k.1 o y (h o y b)
    dsimp only
    split_ifs with e
    swap; · exact old
    rw [serve_seq, Many.serve_pass, Model.answer]
    split_ifs
    swap; · exact old
    show Grows (z.shared.1.1.name Q _ sid t N) _
    rw [name_eq]; split_ifs
    swap; · exact old
    intro o y b
    by_cases d : o = sid
    · subst d; cases (update_self ..).symm.trans b; exact k.2 e.1 e.2.1
    · exact old o y ((update_of_ne d ..).symm.trans b)
  · rename_i c a
    split_ifs; exacts [by rw [Common.serve_map]; exact Leaves.map _ (ps (.ideal c (.inr (.inr (.sum a)))) id h), hr _ h]
  · rename_i c a
    split_ifs; exacts [by rw [Common.serve_map]; exact Leaves.map _ (ps (.ideal c (.inr (.inr (.check a)))) id h), hr _ h]
  · rw [serve_seq]; exact (ps _ (by exact id) h).bind fun _ k => hr _ k
  · exact hr _ h
theorem guessed (g : Fin G) (A : Adversary (many G Q) α) : Sim (fun a b => a.1 = b.1 ∧ ∃ u, Tied (· ∈ C) g a.2 u b.2 ∧ Grows b.2.shared.1.1 u.shared.1.1)
    ((capped _ Q).play C A) ((MoulinUnaided.model Q).play C (atKey g C A)) := by
  rw [many_play, one_play]
  refine .same (p := .draw Stock.key fun s => .draw (each G fun _ => Stock.key) fun k =>
    (A (seen C)).serve (capped _ Q).answer (Many.first C (.ofFn (update k g s)))) ?_ fun σ h t => ?_
  swap; · simp only [lawWith]; rw [PMF.each_update _ G g]
  refine .draw _ fun s => .draw _ fun k => ?_
  have H : Tied (· ∈ C) g (Many.first C (.ofFn (update k g s)) : Cfg G Q) (Many.first C (.ofFn k)) _ := tied_first fun j h => by
    by_cases e : j < G
    · simp [e, update_of_ne (show (⟨j, e⟩ : Fin G) ≠ g from fun a => h (congrArg Fin.val a))]
    · simp [e]
  rw [show (List.ofFn (update k g s)).getD g 0 = s by simp] at H
  refine (Sim.serve (Rel := fun w (z : _ × _) => Tied (· ∈ C) g w z.1 z.2 ∧ Grows z.2.shared.1.1 z.1.shared.1.1) (fun x _ z _ H => ?_) _
    (Prog.Calls.none _ 0) ⟨H, fun _ _ => id⟩).right fun a b t => .ret ⟨t.1, _, t.2⟩
  have m := move H.1 x; have l := names_kept (g := g) x z.1 z.2 H.2
  exact Sim.right ⟨m.1.leaves_right l, m.2.leaves l⟩ fun _ _ t => .ret ⟨t.1.1, t.1.2, t.2⟩
theorem declares_key {P : α → Opened} {p : Outer G Q α} (d : Declares P p) (v : Cfg G Q) : Lists.Declares (fun r => P r.1) (p.serve (keyHost g) v) := by
  induction p generalizing v with
  | ret => trivial
  | draw e k ih => exact fun b => ih b (d b) v
  | ask x k ih =>
    refine Lists.Declares.bind (P₁ := fun _ => reads x) (p := keyHost g x v) ?_ fun r => ⟨WireKeys.leaves_serve (d r.1).1 _ _, ih _ (d r.1).2 _⟩
    have hr (y) : (here y v).Calls Lists.reading 0 :=
      Prog.Calls.via (o := fun _ => false) (k := 0) (fun _ => .call_zero (o := Lists.reading) (by simp [Lists.reading, Lists.reads]) 0) (.none _ 0)
    have ps (y : Move (scheme Q)) (e : Lists.reads y = ∅) : (MoulinUnaided.pass y).Calls Lists.reading 0 := .call_zero (o := Lists.reading) (by simp [Lists.reading, e]) 0
    unfold keyHost
    split
    · refine .none (.ite (.bind (b := 0) (hr _) fun _ => .ite (.bind (b := 0) (ps _ rfl) fun _ => trivial) trivial)
        (.ite (.bind (b := 0) (ps _ rfl) fun _ => .bind (b := 0) (ps _ rfl) fun _ => trivial) (hr _)))
    · exact .none (.bind (b := 0) (hr _) fun _ => .ite (.bind (b := 0) (ps _ rfl) fun _ => trivial) trivial)
    · split_ifs; exacts [fun _ => ⟨.rfl, trivial⟩, .none (hr _)]
    · exact .none (.ite (ps _ rfl).map (hr _))
    · exact .none (.bind (b := 0) (ps _ rfl) fun _ => hr _)
    · exact .none (hr _)
end
theorem by_guess (A : Adversary (many G Q) α) (out : α → Forgery τ) (P : α → Opened) :
    (model G Q).adv (.random Oracle.law) C (fun a r => (fun ok => ok ∧ Unread (out a) (P a) r) <$> (scheme Q).verify () (out a).origin.key (out a).msg (out a).sig) A ≤
      ∑ g ∈ range G, (MoulinUnaided.model Q).adv (.random Oracle.law) C (unread out P) (atKey g C A) := by
  let ask (a : α) : Ora Prop := (scheme Q).verify () (out a).origin.key (out a).msg (out a).sig
  let q := ((capped _ Q).play C A).bind fun r => (r, ·) <$> ask r.1
  have e (W : α → Prop → Cfg G Q → Prop) : q.bind (fun b => .ret (W b.1.1 b.2 b.1.2)) = ((capped _ Q).play C A).bind fun r => (W r.1 · r.2) <$> ask r.1 := by
    simp only [q, Prog.bind_assoc, Prog.map_eq, Prog.bind_ret_left]
  have one : (((capped _ Q).play C A).bind fun r => (fun ok => ok ∧ Unread (out r.1) (P r.1) r.2) <$> ask r.1).Le
      (q.bind fun b => .ret (∃ g ∈ range G, (b.2 ∧ Unread (out b.1.1) (P b.1.1) b.1.2) ∧ BornAt g b.1.2 (out b.1.1).origin)) := by
    rw [e fun a b w => ∃ g ∈ range G, (b ∧ Unread (out a) (P a) w) ∧ BornAt g w (out a).origin]
    refine (tidy_play A).1 _ _ ?_
    rintro a _ ⟨rfl, T⟩
    exact .bind fun b => .ret fun h => let ⟨g, m, x⟩ := T.born h.2.1; ⟨g, m, h, x⟩
  refine (one.pr _).trans ((pr_le_sum _ q (Leaves.of_forall (P := fun _ => True) (fun _ => trivial) q) _
    (fun g b => (b.2 ∧ Unread (out b.1.1) (P b.1.1) b.1.2) ∧ BornAt g b.1.2 (out b.1.1).origin) (range G) fun _ _ => id).trans (sum_le_sum fun g m => ?_))
  rw [e fun a b w => (b ∧ Unread (out a) (P a) w) ∧ BornAt g w (out a).origin]
  refine Prog.Le.pr _ ((guessed ⟨g, mem_range.1 m⟩ A).1 _ _ ?_)
  rintro ⟨a, w⟩ ⟨_, r⟩ ⟨rfl, u, H, N⟩
  refine .bind fun b => .ret fun ⟨⟨ok, U⟩, i, mem, n, sid, st, nt, o⟩ => ⟨ok, .inr ⟨i, mem, party₁.2 ⟨n, _, (H.back i n _ sid st rfl (Ours.free o)).2 _ nt⟩⟩,
    fun sid k old h S z M t nm line => U.2 sid k old h S z M t (H.unamed ▸ N _ _ nm) (H.line line)⟩
theorem toCore_holds : ToCore := fun G Q C A hQ => by
  let B : Adversary (many G Q) (Forgery τ' × Seen G Q) := fun _ => (A (seen' C)).serve listHost (first C)
  let out (r : Forgery τ' × Seen G Q) : Forgery τ := ⟨hold r.1.origin, r.1.msg, r.1.sig⟩
  refine le_trans (Prog.Le.pr _ ((plays' A).1 _ _ ?_)) ((by_guess B out fun r => complete r.2).trans (sum_le_sum fun g _ => ?_))
  · rintro ⟨f, w⟩ ⟨⟨_, u⟩, r⟩ ⟨rfl, H⟩
    simp only [Model.unanswered, Model.forged, Model.valid, Prog.bind_eq, Prog.pure_eq, Prog.map_eq, Prog.bind_assoc, Prog.bind_ret_left]
    exact .bind fun _ => .bind fun _ => .ret fun h => ⟨h.1.1, H.unread h.1.2.1 (Common.Threshold.Refused.Proof.new_bearing.1 h.2)⟩
  refine (unread_core C hQ (atKey g C B) out (fun r => complete r.2) fun _ k => ?_).trans_eq (congrArg (fun D => (Core.game Q).chance (toCore Q C D)) (funext fun _ => ?_))
  · exact Lists.Declares.map _ (declares_key (declares_serve ..).2 _) fun _ => .rfl
  · refine congrArg (Prog.draw _) (funext fun k => ?_)
    show out <$> Prod.fst <$> _ = Prod.fst <$> Prog.serve _ (out <$> _) _
    rw [Common.serve_map, Functor.map_map, Functor.map_map]; rfl
theorem counted : Counted := fun G Q C A n M g hn hM => by
  have calls (i) : Law.Calls Move.isOracle (unlist C A i) (n + M) := by
    refine law_map _ (law_mono (law_serve (k := 1) (k' := 1) (fun x s => ?_) (hn _) (hM _) _) (by omega))
    rw [ite_self]; exact (cheap G Q).oracles x s
  have := atKey_counts (C := C) g calls fun i => law_map _ ((cheap G Q).sends (hM _) _)
  rwa [show n + M + 39 * (64 * M) = n + 2497 * M by omega, show 2 * (64 * M) = 128 * M by omega] at this
set_option exponentiation.threshold 600 in
theorem core_le {B : Adversary (scheme Q) (Forgery τ)} {α n M} (range : IdealSigner.Range Q.signer α) (hn : ∀ i, Law.Calls Move.isOracle (B i) n)
    (hM : Sends Move.isOracle B M) (cap : n + 558 * M ≤ 2 ^ 256) :
    (Core.game Q).chance (toCore Q C B) ≤ IdealSigner.bound Q.resharings Q.attempts α (IdealSigner.toLattices Q.signer (reduction Q C B)) + Q.extra n M ∧
    (Core.game Q).chance (toCore Q C B) ≤ IdealSigner.bound Q.resharings Q.attempts α (IdealSigner.toForgery Q.signer (reduction Q C B) + hashed n M / 2 ^ 512) +
      Q.extra n M := by
  obtain ⟨c, s⟩ := MoulinUnaided.counted Q C B _ _ hn hM
  obtain ⟨f, l, m⟩ := IdealSigner.secure_classical Q.signer α _ _ _ range c s (by omega)
  have e : ((1 : ℕ) : ℝ) * ((n + 462 * M : ℕ) : ℝ) + ((64 * (96 * M + 2) : ℕ) : ℝ) = hashed n M := by unfold hashed; push_cast; ring
  simp only [Gains.counted, e, mul_one_div] at f m
  have o := Core.simulated Q (toCore Q C B)
  unfold Caps.extra reduction
  simp only [Caps.signer] at f l m o ⊢
  exact ⟨by linarith, by linarith⟩
theorem secure : Secure := fun G Q C A α n M h1 range hn hM cap => by
  have each (g) := core_le (C := C) range (counted G Q C A n M g hn hM).1 (counted G Q C A n M g hn hM).2 cap
  have sum {f : ℕ → ℝ} {x : ℝ} (h : ∀ g, (Core.game Q).chance (toCore Q C (atKey g C (unlist C A))) ≤ f g + x) : forgery G Q C A ≤ ∑ g ∈ Finset.range G, f g + G * x :=
    (toCore_holds G Q C A h1).trans ((sum_le_sum fun g _ => h g).trans_eq (by rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]))
  exact ⟨sum fun g => (each g).1, sum fun g => (each g).2⟩
end MoulinUnaided.Lists.Keys
