import MoulinUnaided.Proof.Whole.Committees.OnePathGate
import MoulinUnaided.Proof.Whole.Flat.OnePathStep
import MoulinUnaided.Proof.Whole.Flat.PathFly
import MoulinUnaided.Proof.Whole.Flat.PathGateTop
open Common MoulinUnaided.Box MoulinUnaided.Engine.Witness MoulinUnaided.Whole.Committees MoulinUnaided.Whole.Committees.OneWorld MoulinUnaided.Whole.Lines
noncomputable section
namespace MoulinUnaided.Whole.Real.Path
open Classical Finset MoulinUnaided.Join
open Moulin.Engine hiding Fq q
open MoulinUnaided.Engine.Witness.Walk
open MoulinUnaided.Whole.Pairwise.KemCode (Table Hash Ans)
open MoulinUnaided.Whole.Pairwise.OnHosts (atopHost atop_host)
open MoulinUnaided.Whole.Pairwise.OnHosts.Carry (Level Both go_both store_runs both_svc)
open MoulinUnaided.Whole.DigestLayer.Seeded.Follow (up)
open MoulinUnaided.Whole.DigestLayer.Seeded.Follow.Even (Equal Quiet carries_same reads_same free_same)
open MoulinUnaided.Whole.Committees.Wit (idle)
open MoulinUnaided.Whole.Parts.Sizes.Path (settled turn cut under walk_right eval_walk comp_call comp_pure Fixed matrix Kinds turn_up listed_on listed_cut Asking asking_mapM asking_fold pos_last)
open _root_.Common (Two ofCoins right NoDraw)
open _root_.Common (Nothing)
open Common.Hop (eval)
variable {G : Box.Setup} {α : Type} {s : Places} {k : Kit G} {last : α → State G → Moulin.Proof.Box.X Bool} {t : Pairwise.KemCode.Table}
  {Ω : Fixed (old s k last t)} {ρ : ℕ}
attribute [local irreducible] LatticeCommit.comKeys Layout.layoutOf Layout.placing

def Sent (x : OneWorld.Call (settled k t) (Lines.world s (settled k t) last)) : Prop := (∃ c, x = .take c) ∨ ∃ l y e, x = .act (.go (l, y) e)
variable (s k last t) in
abbrev Caller := Prog (OneWorld.Call (settled k t) (Lines.world s (settled k t) last)) (OneWorld.Call.Reply _ _)
variable (Ω ρ) in
abbrev Relayed {β : Type} (p : Caller s k last t β) :=
  Walk.Under (raised Ω) (game s k last).host (p.via (relay s k last t (G.on ρ)))
variable {z z₁ : (old s k last t).σ} {z' : (game s k last).σ} {β γ : Type}
theorem Relayed.bind {p : Caller s k last t β} {f : β → Caller s k last t γ} {a b z₁' z₂'}
    (h : Relayed Ω ρ p z' a z₁') (h' : Relayed Ω ρ (f a) z₁' b z₂') : Relayed Ω ρ (p >>= f) z' b z₂' :=
  (congrArg (Walk.Under _ _ · z' b z₂') (Hop.via_bind ..)).mpr (Walk.Under.bind h h')
open MoulinUnaided.Whole.Committees.Wit (make nonce mingled) in
open MoulinUnaided.Whole.Lines.Wit (turns go stage steers) in
theorem steered {Ω : Fixed (old s k idle t)} {z' b first script e h n y y' y₂ u₁ u₂ u₃ u₄} (s₁ : Relayed Ω ρ (call (.take b)) z' (some n) u₁)
    (s₂ : Relayed Ω ρ (turns (make n) fun _ j => go (.start j (make n) 0) (first j)) u₁ y u₂)
    (s₃ : Relayed Ω ρ (List.foldlM (stage (make n) ((Parts.rules G k.nb).lay (make n)) (Wit.nonce <| y ·)) y script) u₂ y' u₃)
    (s₄ : Relayed Ω ρ (go (.gate 0) (mingled y' e h)) u₃ y₂ u₄) (q : y₂.any (·.1.1.isSome)) :
    Relayed Ω ρ (steers s (settled k t) b first script e h) z' true u₄ :=
  s₁.bind (s₂.bind (s₃.bind (s₄.bind (q ▸ .ret _))))
theorem run_back {p : Caller s k last t β} {a} (w : Walk.Under Ω (old s k last t).host p z a z₁) (f : Fine ρ z₁) : Fine ρ z :=
  Walk.Under.back (h := (old s k last t).host) (fun _ _ _ _ w f => fine_back w f) w f
variable (hΩ : Tabled Ω) (ok : k.Ok) (few : #(G.on ρ) ≤ 255)
include hΩ ok few
theorem relay_call {x r} (hx : Sent x) (w : Walk Ω ((old s k last t).host x z) (r, z₁)) (f : Fine ρ z) (b : Beside z z') :
    ∃ z₁', Relayed Ω ρ (call x) z' r z₁' ∧ Beside z₁ z₁' := by
  rcases hx with ⟨c, rfl⟩ | ⟨l, y, e, rfl⟩
  · exact (take_step hΩ ok w b).imp fun _ h => ⟨Walk.bind h.1 (.ret _), h.2⟩
  · obtain ⟨r', z₁', p, rfl, b'⟩ := go_step hΩ ok few w f b
    exact ⟨z₁', Walk.bind p (.ret _), b'⟩
theorem relay_run {p : Caller s k last t β} (hp : Asking Sent p) {a} (w : Walk.Under Ω (old s k last t).host p z a z₁)
    (f : Fine ρ z₁) (b : Beside z z') : ∃ z₁', Relayed Ω ρ p z' a z₁' ∧ Beside z₁ z₁' := by
  induction p generalizing z z' with
  | ret c => cases w; exact ⟨z', .ret _, b⟩
  | draw _ g ih => cases w with | draw c hc w => exact (ih c (hp c) w b).imp fun _ h => ⟨.draw c hc h.1, h.2⟩
  | ask x g ih =>
    obtain ⟨r, h1, h2⟩ := Walk.split (p := (old s k last t).host x z) w
    have f₁ : Fine ρ r.2 := run_back (p := g r.1) h2 f
    obtain ⟨z₂, p₁, b₁⟩ := relay_call hΩ ok few hp.1 h1 (fine_back h1 f₁) b
    exact (ih r.1 (hp.2 _) h2 b₁).imp fun _ h => ⟨p₁.bind h.1, h.2⟩
omit hΩ ok few
theorem raised_mem (h : ∀ y, Ω (.inr y) ∈ ((old s k last t).ν y).support) (y) :
    raised Ω (.inr y) ∈ ((game s k last).ν y).support := by
  rcases y with e | ((y | p) | y) | y
  exacts [e.elim, PMF.mem_support_uniformOfFintype (α := Out) _, PMF.mem_support_uniformOfFintype (α := ExpandA.Stream) _,
    h (.inr (.inl y)), h (.inr (.inr y))]
theorem pos_of_relay (h : ∀ y, Ω (.inr y) ∈ ((old s k last t).ν y).support) {i u₀ u p}
    (start : Walk (raised Ω) ((game s k last).first ()) (i, u₀)) (run : Relayed Ω ρ p u₀ true u) (c : Unflagged u) :
    0 < (clean s k last).chance fun _ => p.via (relay s k last t (G.on ρ)) := by
  unfold clean
  exact pos_last (game s k last) (fun z => Unflagged z) (raised_mem h) start run c
end MoulinUnaided.Whole.Real.Path

namespace MoulinUnaided.Whole.Committees.Wit.Even
open Classical Finset MoulinUnaided.Join
open Moulin.Engine hiding Fq q
open MoulinUnaided.Engine.Witness
open MoulinUnaided.Engine.Witness.Walk hiding Shows st does acts_reply below mid
open MoulinUnaided.Engine.Witness.Enter (crew Ahead echoAt Keeps)
open Moulin.Proof.Late.Wit (E Halt mem_all place blind index)
open MoulinUnaided.Engine.Witness.Small (lone)
variable {G : Box.Setup} {π : Plan G} {OK : (z : (V G).Z) → (V G).V z} {h : Box.Party G} {r : Box.Party G → Moulin.Proof.Late.Wit.Halt G}
theorem walks_board {y₀ out} {a : Box.Party G → Moulin.Engine.Kept (E G)} (g : Good π) (hh : lead (G.on π.ρ) = some h) (ht : π.t.Ok) (hR : 0 < G.R)
    (hc : 0 < G.coins) (cap : 0 < π.k.N.cap) (hb : π.blk.str π.blk = lone (G := E G) y₀) (hout : (a h).out = some out)
    (h2 : Ahead π.t (π.law.lay π.t) 0 (fun j => if j ∈ π.t.old ∪ π.t.new then some (a j) else none) r) (h1 : ∀ j ∈ π.t.old,
      Enter.Hops (crew (scene π.law (lone y₀) π.t) j) (r j) ∧ (r j).Obeys True ((List.range' 0 21).map (echoAt π.t 14 j)) Enter.Keeps) :
    ∃ OG, ∃ (script : List (Flight G)), ∃ last y y' y₂ t₁ X t, script.length = 21 ∧ X.b.runs = π.hon.map (began π) ∧
      Path π OK OG (Wit.turns π.t fun _ j => Wit.go (.start j π.t 0) (opening π)) (pack zero (empty π)) y t₁ ∧
      Path π OK OG (script.foldlM (Wit.stage π.t (π.law.lay π.t) (nonce <| y ·)) y) t₁ y' (pack zero X) ∧
      Path π OK OG (Wit.go (.gate 0) (mingled y' last h)) (pack zero X) y₂ t ∧ y₂.any (·.1.1.isSome) ∧ Wit.Unflagged π.s π.k t.2 := by
  have ho : h ∈ π.t.old := (mem_sdiff.1 (lead_mem hh)).1
  have hs' : ∀ j ∈ π.t.old ∪ π.t.new, (if j ∈ π.t.old ∪ π.t.new then some (a j) else none).isSome := fun j hj => by rw [if_pos hj]; rfl
  obtain ⟨vals, hv⟩ := play_loop (OK := OK) (z := zero) g hh rfl hs' (List.range 21) 0 r rfl h2
    (fun j hj => ⟨_, (h1 j hj).2⟩) fun _ j hj m k' e => Moulin.Proof.Late.Wit.blind hj (e ▸ (h1 j hj).1)
  let OG (p : Point (E G)) : Val (E G) := vals (place p.2.1)
  obtain ⟨sl, y, X, p1, B, ns⟩ := play_starts (OK := OK) (OG := OG) (z := zero) (r := r) g ht hc ⟨⟨0, cap⟩⟩ fun j hj =>
    ⟨by rw [hb]; exact (h1 j hj).1, Enter.Ahead.ne h2 hs' (mem_all.2 hj), by
      have := (h1 j hj).2
      rcases e : r j with _ | ⟨m, k'⟩
      · rfl
      · rw [e] at this
        obtain ⟨_, e', -⟩ := this
        exact (List.cons.inj e').1.symm.trans (by simp [echoAt])⟩
  obtain ⟨script, ls, y', X', cs, giv, r', p2, B', len, q⟩ := hv OG (fun i _ e he _ _ => congrArg vals (index ho he).symm) sl [] _ y X rfl B
  obtain ⟨y₂, t, p3, q⟩ := play_gate (OK := OK) (OG := OG) (a := a) g hh hR B' len
    (fun j hj => (q j hj).trans (congrArg _ (if_pos (mem_all.2 hj)))) hout
  exact ⟨OG, script, gift π sl h cs r', y, y', y₂, _, X', t, ls, B'.glob.runs, p1, ns ▸ p2, p3, q⟩
end MoulinUnaided.Whole.Committees.Wit.Even

namespace MoulinUnaided.Whole.Real.Path
open Classical Finset MoulinUnaided.Join
open Moulin.Engine hiding Fq q
open MoulinUnaided.Engine.Witness.Walk
open MoulinUnaided.Whole.Committees.Wit (facts hosted passes_key hosts lead_mem idle)
open MoulinUnaided.Whole.Parts.Sizes.Path (settled Fixed Asking asking_mapM asking_fold fromTable table_mem table_h)
open MoulinUnaided.Whole.Committees.Wit.Even (Plan Good outer top stops lone_block walks_board opens answers zero)
theorem gates : Gates := fun G l k t w v b ro ok ⟨room, hR, pass, hn, cap, hct, c₀, any⟩ hl h hh => by
  obtain ⟨sh, ht, listed⟩ := facts room pass
  have hG := room.1
  have hc := Wit.lead_mem hh
  obtain ⟨y₀, a, r, hout, h2, h1⟩ := stops k.nb hG ht (mem_sdiff.1 hc).1
  obtain ⟨out, hout⟩ := Option.isSome_iff_exists.1 hout
  obtain ⟨blk, hb⟩ := lone_block (G := G) y₀
  obtain ⟨d, hd, -⟩ := hosted pass sh hc
  let p := (Pairwise.OnHosts.Drawn.of (k.K.at t) w v).pk
  let ρ := k.number (k.index b) (ro.shape p)
  let π : Plan G := ⟨l, settled k t, ρ, ro.keys, .of (k.K.at t) w v, fun i => (hosts p ρ ro.keys i).getD d, c₀, blk⟩
  have host (i) (hi : i ∈ π.Crew) : hosts π.dr.pk π.ρ π.keys i = some (π.H i) ∧ π.dr.pk (π.H i) = π.listed i := by
    obtain ⟨x, hx, px⟩ := hosted pass sh hi
    have : π.H i = x := congrArg (·.getD d) hx
    exact this ▸ ⟨hx, px⟩
  have size : #π.t.old = ro.size := (sh.counts (hG.2 ρ).1).1
  have few : #(G.on ρ) ≤ 255 := size.le.trans (pass.2.1.2.2.1.trans (by decide))
  have g : Wit.Even.Good π := ⟨any, size ▸ ⟨hn, cap, pass.2.1.2.2.1.trans (by decide)⟩, fun i hi => passes_key pass sh hi, hct, host,
    fun i hi i' hi' q => Wit.apart pass sh hG hi hi' (host i hi).1 (q ▸ (host i' hi').1), hl,
    listed _ fun _ _ => rfl⟩
  obtain ⟨OG, script, e, y, y', y₂, t₁, X, t₃, ls, runs, p1, p2, p3, q1, q2⟩ :=
    walks_board (OK := fromTable t) g hh ht hR room.2.2.2.1 room.2.2.2.2 hb hout h2 h1
  obtain ⟨i, t₀, start, p0⟩ := Wit.Even.opens (π := π) (OK := fromTable t) (OG := OG) rfl pass rfl rfl
  let Ω : Fixed (old π.s k idle t) := outer (W₀ := Nothing) (fun _ => ()) (top π (fromTable t) OG)
  have read (O y) : outer (W₀ := Nothing) (fun _ => ()) (top π O OG) (.inr (Wit.oracle (l := π.s) (k := π.k) y)) = O y := rfl
  have hΩ : Tabled Ω := ⟨fun x => (read _ _).trans (table_h x), fun _ => read _ _⟩
  have f₂ : Fine (s := l) (k := k) (last := idle) (t := t) ρ (Wit.Even.pack zero X) := by
    refine ⟨fun y hy => List.mem_singleton.1 hy ▸ rfl, fun x => ?_⟩
    simp only [Wit.Even.pack, Wit.Even.inner, Wit.Even.rows]
    by_cases e : x = 0
    · rw [e, Function.update_self]
      intro y hy
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 (runs ▸ hy)
      obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hj
      exact ⟨Wit.Even.seat_old hn, nofun, (union_self _).le⟩
    · rw [Function.update_of_ne e]; exact nofun
  have turns {f : ℕ → Box.Party G → Lines.Wit.Hub π.s π.k (Wit.Said π.k)} (h : ∀ n j, Asking Sent (f n j)) :
      Asking Sent (Wit.turns π.t f) := (asking_mapM (fun _ => h _ _) _).bind fun _ => trivial
  have go (x e) : Asking Sent (Wit.go (l := π.s) (k := π.k) x e) := ⟨.inr ⟨_, _, _, rfl⟩, fun _ => trivial⟩
  have stage (a n) : Asking Sent (Wit.stage (l := π.s) (k := π.k) π.t (π.law.lay π.t) (Wit.nonce <| y ·) a n) := by
    unfold Wit.stage
    exact turns fun _ _ => go _ _
  have f₁ : Fine ρ t₁ := run_back (Ω := Ω) p2 f₂
  have f₀ := run_back (Ω := Ω) p1 f₁
  obtain ⟨i', u₀, s₀, b₀⟩ := first_step hΩ ok start
  obtain ⟨u₁, s₁, b₁⟩ := relay_call hΩ ok few (.inl ⟨b, rfl⟩) (under_call.1 p0) (run_back (Ω := Ω) p0 f₀) b₀
  obtain ⟨u₂, s₂, b₂⟩ := relay_run hΩ ok few (turns fun _ _ => go _ _) p1 f₁ b₁
  obtain ⟨u₃, s₃, b₃⟩ := relay_run hΩ ok few (asking_fold (fun a n => stage a n) _ _) p2 f₂ b₂
  obtain ⟨u₄, s₄, b₄⟩ := relay_call hΩ ok few (.inr ⟨_, _, _, rfl⟩) (under_call.1 p3) f₂ b₃
  have mem := answers (π := π) (OK := fromTable t) (OG := OG) table_mem
  exact ⟨_, script, e, ls, pos_of_relay (Ω := Ω) mem s₀ (steered s₁ s₂ s₃ s₄ q1) (b₄.clean q2)⟩
theorem reached : Reached := by
  obtain ⟨G, k, ok, h⟩ := Parts.Sizes.Path.primes
  refine ⟨G, k, ok, fun t u hu => ?_⟩
  obtain ⟨w, v, b, r, p, h1, h2, h3⟩ := h t u hu
  exact ⟨w, v, b, r, p, h1, h2, h3, fun l hl => (Wit.Even.Fly.early p.1 p.2.2.1).2 l (h3 ▸ hl)⟩
end MoulinUnaided.Whole.Real.Path
