//! Unchanged Simplex engines over the relay, on links with delay and limited bandwidth.
//! N = 10 and f = 3 unless a test says otherwise. Each claim stands beside a control.

mod scene;

use chain_relay::Settings;
use chain_scheme::RustCrypto;
use scene::{Corrupt, Form, Lies, Outcome, Scene, Toy, Votes, ms, play};
use std::{
    num::{NonZeroU32, NonZeroU64},
    time::Duration,
};

const N: usize = 10;
/// A list of seven signatures.
const LIST: f64 = 23_200.0;
/// Three hops of 50 ms with their jitter, the grace, and a little for transmission.
const ONE_PULL: f64 = 3.0 * 65.0 + 25.0 + 10.0;

const DRAW: Lies = Lies {
    draw: true,
    reshape: false,
    equivocate: false,
    withhold: false,
    forge: false,
    prime: false,
    invent: false,
};

fn relay() -> Form {
    Form::Relay(Settings::default())
}

/// A relay that announces and never asks.
fn mute() -> Form {
    let hour = Duration::from_secs(3600);
    Form::Relay(Settings { grace: hour, timeout: hour, ..Settings::default() })
}

fn run(scene: &Scene) -> Outcome {
    let outcome = play::<Toy>(scene);
    println!("{:?}: {}", scene.form, outcome.line());
    assert!(!outcome.framed(scene.n), "an honest peer was blocked");
    outcome
}

fn acting(form: Form, votes: Votes, lies: Lies) -> Scene {
    Scene { corrupt: Corrupt::Acting(votes, lies), ..Scene::new(N, form) }
}

#[test]
fn calm_views_carry_no_list() {
    let (ours, plain) = (run(&Scene::new(N, relay())), run(&Scene::new(N, Form::Plain)));
    assert!(ours.bytes(1).0 < 0.03 * ours.bytes(0).0 && ours.counts.iter().all(|counts| counts.asked == 0));
    assert!(plain.bytes(1).0 > 6.0 * plain.bytes(0).0);
    assert!(ours.view_ms() <= plain.view_ms() && ours.nullified() == 0);
}

#[test]
fn figures_count_the_views_and_the_peers_of_the_span() {
    // A turn gives the figures of a long run, wherever in a view the warm-up ends.
    let even = Scene { jitter: 0, end: ms(11_000), ..Scene::new(N, relay()) };
    let long = run(&even);
    let near = |turn: f64, long: f64| (turn / long - 1.0).abs() < 0.02;
    for warm in [1000, 1025, 1050, 1075, 1100] {
        let turn = run(&Scene { one_turn: true, warm: ms(warm), ..even.clone() });
        assert!(turn.views() == N as f64 && turn.blocks() == N && turn.end < ms(3000), "{warm}");
        assert!(near(turn.view_ms(), long.view_ms()), "{warm}");
        assert!([0, 1].iter().all(|channel| near(turn.bytes(*channel).0, long.bytes(*channel).0)), "{warm}");
    }
    // Under plain Simplex each validator sends two lists a view to nine peers, be it early or late at the ends.
    let far = |a, b| if (1..=3).contains(&a) || (1..=3).contains(&b) { 150 } else { 50 };
    let starved = acting(Form::Plain, Votes::StarveAndRest(3), Lies::default());
    let calm = Scene::new(N, Form::Plain);
    for (scene, seed) in [(&calm, 1), (&calm, 2), (&starved, 1), (&starved, 2)] {
        let turn = run(&Scene { one_turn: true, delay: far, end: ms(11_000), seed, ..scene.clone() });
        let (mean, most) = turn.bytes(1);
        assert!(near(mean, 18.0 * LIST) && near(most, 18.0 * LIST), "{mean} {most}");
    }
    // The same holds if the warm-up ends while the last validator, which is far, is a view behind the others.
    let last = |a, b| if a == N - 1 || b == N - 1 { 150 } else { 50 };
    for warm in [2200, 2300, 2400] {
        let turn = run(&Scene { one_turn: true, delay: last, warm: ms(warm), ..calm.clone() });
        let (mean, most) = turn.bytes(0);
        assert!(near(mean, long.bytes(0).0) && most - mean < 1.0, "{warm}: all send as many votes");
        assert!(near(turn.bytes(1).0, 18.0 * LIST), "{warm}");
    }
    // Two votes a view at most, to six peers: notarize and finalize, or nullify alone if the leader is down.
    let down = run(&Scene { corrupt: Corrupt::Down, ..Scene::new(N, relay()) });
    assert!(down.bytes(0).0 < 2.0 * 6.0 * 3400.0, "{}", down.bytes(0).0);
}

#[test]
#[should_panic(expected = "did not end its turn")]
fn a_turn_that_does_not_fit_gives_no_figures() {
    run(&Scene { one_turn: true, end: ms(1500), ..Scene::new(N, relay()) });
}

#[test]
fn calm_views_across_regions_carry_almost_none() {
    let delay = |a: usize, b: usize| {
        [[2, 35, 70, 110], [35, 2, 45, 80], [70, 45, 2, 120], [110, 80, 120, 2]][a % 4][b % 4]
    };
    let scene = |form| Scene { delay, jitter: 1, ..Scene::new(N, form) };
    let eager = Settings { grace: Duration::ZERO, hold: Duration::ZERO, share: None, ..Settings::default() };
    let (ours, control) = (run(&scene(relay())), run(&scene(Form::Whole(eager))));
    assert!(ours.bytes(1).0 < 0.05 * ours.bytes(0).0);
    assert!(control.bytes(1).0 > 0.1 * control.bytes(0).0);
}

#[test]
fn f_silent_validators_cost_no_time() {
    let scene = |form| Scene { corrupt: Corrupt::Down, warm: ms(4000), end: ms(9000), ..Scene::new(N, form) };
    let (ours, plain) = (run(&scene(relay())), run(&scene(Form::Plain)));
    assert!(ours.blocks() >= plain.blocks() && ours.blocks() > 20);
    assert!(ours.bytes(1).0 < 0.03 * ours.bytes(0).0);
}

#[test]
fn a_validator_on_a_thin_downlink_catches_up_after_a_cut() {
    let scene = |form| Scene {
        downlink: |peer| if peer == 0 { 20_000_000 } else { 1_000_000_000 },
        cut: Some((1, ms(2000), ms(4000))),
        end: ms(7000),
        ..Scene::new(N, form)
    };
    let median = |outcome: &Outcome| outcome.spreads()[outcome.spreads().len() / 2];
    let (ours, plain) = (run(&scene(relay())), run(&scene(Form::Plain)));
    assert!(ours.caught_up(0, ms(4000)).unwrap() <= ms(400) && median(&ours) < 30.0);
    assert!(median(&plain) > 200.0);
}

#[test]
fn a_starved_validator_keeps_up_on_a_downlink_that_just_carries_the_votes() {
    let scene = |form| Scene {
        n: 13,
        downlink: |peer| if peer == 1 { 6_000_000 } else { 1_000_000_000 },
        end: ms(9000),
        ..acting(form, Votes::Starve(3), Lies::default())
    };
    let behind = |outcome: Outcome| outcome.finalized(0, outcome.end) - outcome.finalized(1, outcome.end);
    assert!(behind(run(&scene(relay()))) <= 2);
    assert!(behind(run(&scene(Form::Whole(Settings::default())))) > 5);
}

#[test]
fn a_lone_holder_reaches_all_within_one_pull() {
    let ours = run(&acting(relay(), Votes::OneHolder, Lies::default()));
    assert!(ours.longest_spread() <= ONE_PULL && ours.nullified() == 0);
    assert!(ours.counts.iter().map(|counts| counts.pulled).sum::<u64>() > 50);
    // With no ask the chain stops in its first second, so the span opens at the start.
    let mute = run(&Scene { warm: ms(0), ..acting(mute(), Votes::OneHolder, Lies::default()) });
    assert!(mute.spreads().last().is_some_and(|spread| *spread > 1000.0));
}

#[test]
fn timers_must_allow_for_one_pull() {
    // One pull takes about 190 ms here. A view then needs one more delay to its proposal, and two to its votes.
    let scene = |form, leader, certification| Scene {
        leader_timeout: ms(leader),
        certification_timeout: ms(certification),
        ..acting(form, Votes::OneHolder, Lies::default())
    };
    assert_eq!(run(&scene(relay(), 270, 340)).nullified(), 0);
    assert_eq!(run(&scene(Form::Plain, 150, 220)).nullified(), 0);
    assert!(run(&scene(relay(), 150, 220)).nullified() > 2);
}

#[test]
fn a_quota_that_just_fits_the_announcements_slows_pulls_and_stops_nothing() {
    for quota in [20, 5] {
        let scene =
            |form| Scene { quota, end: ms(11_000), ..acting(form, Votes::OneHolder, Lies::default()) };
        let (ours, plain) = (run(&scene(relay())), run(&scene(Form::Plain)));
        assert!(ours.blocks() >= 10 && 2 * ours.blocks() >= plain.blocks(), "{quota}");
    }
}

#[test]
fn a_lone_holder_sends_at_most_f_signatures_to_each_honest_peer() {
    let each = |outcome: &Outcome| outcome.counts[0].filled_bytes as f64 / outcome.counts[0].filled as f64;
    for reshape in [false, true] {
        let ours = run(&acting(relay(), Votes::OneHolder, Lies { reshape, ..Lies::default() }));
        assert!(each(&ours) <= 3.0 * 3309.0 + 40.0 && ours.longest_spread() <= ONE_PULL);
    }
    let whole = run(&acting(Form::Whole(Settings::default()), Votes::OneHolder, Lies::default()));
    assert!(each(&whole) > 0.99 * LIST);
}

#[test]
fn false_announcers_delay_a_pull_by_a_few_rounds() {
    let lies = Lies { withhold: true, ..Lies::default() };
    let scene = |form| Scene {
        n: 25,
        one_queue: true,
        shuffled: true,
        warm: ms(0),
        end: ms(7000),
        ..acting(form, Votes::OneHolderShown, lies)
    };
    let ours = run(&scene(relay()));
    assert!(ours.longest_spread() > ONE_PULL + 50.0 && ours.longest_spread() <= ONE_PULL + 2.0 * 200.0);
    assert!(ours.nullified() <= 1);
    let patient = Settings { timeout: Duration::from_secs(3600), ..Settings::default() };
    assert!(run(&scene(Form::Relay(patient))).longest_spread() > 1000.0);
}

#[test]
fn cheaters_that_run_up_a_search_ahead_of_time_do_not_drain_a_starved_validator() {
    let scene = |lies| Scene {
        n: 31,
        one_queue: true,
        shuffled: true,
        end: ms(8000),
        ..acting(relay(), Votes::Starve(10), lies)
    };
    let primed = run(&scene(Lies { prime: true, withhold: true, ..Lies::default() }));
    let calm = run(&scene(Lies::default()));
    assert!(primed.counts.iter().map(|counts| counts.refused).sum::<u64>() < 20);
    assert!(primed.received[1] < 3 * calm.received[1] && primed.longest_spread() <= ONE_PULL + 3.0 * 200.0);
    assert!(4 * primed.blocks() >= 3 * calm.blocks());
}

#[test]
fn forged_lists_get_their_senders_blocked_and_the_true_list_follows() {
    let lies = Lies { forge: true, ..Lies::default() };
    let ours = run(&Scene { warm: ms(0), ..acting(relay(), Votes::OneHolder, lies) });
    assert!(!ours.blocked.is_empty() && ours.longest_spread() <= 2.0 * ONE_PULL);
    assert!(run(&acting(relay(), Votes::OneHolder, Lies::default())).blocked.is_empty());
}

#[test]
fn a_flood_of_asks_draws_a_bounded_share() {
    let lies = Lies { draw: true, ..Lies::default() };
    let scene = |form| Scene { n: 16, warm: ms(4000), end: ms(7000), ..acting(form, Votes::Nobody, lies) };
    let (list, f) = (11.0 * 3309.0, 5.0);
    let lists = |outcome: &Outcome| (2 * outcome.blocks() + outcome.nullified()) as f64;
    let per_list = |outcome: &Outcome| outcome.bytes(1).1 * outcome.views() / lists(outcome);
    let ours = run(&scene(relay()));
    let free = run(&scene(Form::Relay(Settings { share: None, ..Settings::default() })));
    assert!(per_list(&ours) < 2.2 * list, "{}", per_list(&ours) / list);
    assert!(per_list(&free) > 0.95 * f * list);
}

#[test]
fn on_a_narrow_uplink_with_one_queue_the_price_keeps_votes_moving() {
    let scene = |share| Scene {
        n: 25,
        uplink: |_| 40_000_000,
        one_queue: true,
        warm: ms(3000),
        end: ms(8000),
        ..acting(Form::Relay(Settings { share, ..Settings::default() }), Votes::Nobody, DRAW)
    };
    assert!(run(&scene(NonZeroU32::new(2))).blocks() as f64 > 1.2 * run(&scene(None)).blocks() as f64);
}

#[test]
fn a_paced_lone_holder_lets_the_first_askers_serve_the_rest() {
    let scene = |rate| Scene {
        n: 37,
        uplink: |_| 30_000_000,
        one_queue: true,
        shuffled: true,
        end: ms(7000),
        ..acting(Form::Relay(Settings { rate, ..Settings::default() }), Votes::OneHolder, DRAW)
    };
    let (paced, unpaced) = (run(&scene(NonZeroU64::new(3_000_000))), run(&scene(None)));
    assert!(paced.nullified() == 0 && paced.blocks() as f64 > 1.3 * unpaced.blocks() as f64);
}

#[test]
fn the_pace_ends_a_stall_in_which_cheaters_draw_at_each_repeat() {
    let scene = |rate, lies| Scene {
        n: 25,
        uplink: |_| 3_000_000,
        one_queue: true,
        cut: Some((1, ms(3000), ms(13_000))),
        warm: ms(13_000),
        end: ms(25_000),
        ..acting(Form::Relay(Settings { rate, ..Settings::default() }), Votes::Nobody, lies)
    };
    assert!(run(&scene(NonZeroU64::new(3_000_000 / 16), DRAW)).blocks() >= 8);
    assert!(run(&scene(None, DRAW)).blocks() <= 2);
    assert!(run(&scene(None, Lies::default())).blocks() >= 8);
}

#[test]
fn invented_announcements_cost_little() {
    let ours = run(&acting(relay(), Votes::OneHolder, Lies { invent: true, ..Lies::default() }));
    let calm = run(&acting(relay(), Votes::OneHolder, Lies::default()));
    assert!(ours.longest_spread() <= ONE_PULL && ours.blocks() + 2 >= calm.blocks());
    assert!(ours.counts[1].asked > 500 && ours.bytes(1).0 < calm.bytes(1).0 + 0.05 * calm.bytes(0).0);
    assert!(ours.stored < calm.stored + 100_000);
}

#[test]
fn starved_far_validators_lose_no_view_when_early_votes_are_replayed() {
    let scene = |form| Scene {
        n: 13,
        delay: |a, b| if (1..=4).contains(&a) || (1..=4).contains(&b) { 120 } else { 10 },
        jitter: 1,
        end: ms(9000),
        ..acting(form, Votes::StarveAndRest(4), Lies::default())
    };
    let ours = run(&scene(relay()));
    assert!(ours.nullified() == 0 && ours.longest_spread() <= 3.0 * 123.0 + 25.0 + 10.0);
    assert!(ours.counts[1].replayed > 20);
    assert!(run(&scene(Form::Relay(Settings { replay: false, ..Settings::default() }))).nullified() >= 2);
}

#[test]
fn a_vote_that_reaches_the_engine_twice_frames_nobody_even_under_leaders_that_equivocate() {
    let lies = Lies { equivocate: true, ..Lies::default() };
    let far = |a: usize, b: usize| if (1..=3).contains(&a) || (1..=3).contains(&b) { 120 } else { 10 };
    let scene =
        |votes| Scene { delay: far, jitter: 1, warm: ms(0), end: ms(5000), ..acting(relay(), votes, lies) };
    for votes in [Votes::All, Votes::OneHolder, Votes::StarveAndRest(2)] {
        let ours = run(&scene(votes));
        assert!(ours.blocks() > 3, "{votes:?}");
        for echo in [30, 150, 400] {
            assert!(run(&Scene { echo: Some(ms(echo)), ..scene(votes) }).blocks() > 3);
        }
    }
    // The relay's own replays, at validators that fall behind.
    let far = |a: usize, b: usize| if (1..=4).contains(&a) || (1..=4).contains(&b) { 120 } else { 10 };
    let ours = run(&Scene { n: 13, delay: far, end: ms(9000), ..scene(Votes::Starve(2)) });
    assert!(ours.counts.iter().map(|counts| counts.replayed).sum::<u64>() > 0);
    // The engines do notice the leaders.
    assert!(!run(&scene(Votes::All)).blocked.is_empty());
}

#[test]
fn after_a_long_stall_on_narrow_uplinks_the_chain_resumes() {
    let scene = |form| Scene {
        uplink: |_| 4_000_000,
        cut: Some((4, ms(3000), ms(9000))),
        end: ms(14_000),
        ..Scene::new(N, form)
    };
    let (ours, plain) = (run(&scene(relay())), run(&scene(Form::Plain)));
    assert!(ours.resumed(ms(9000)).unwrap() <= ms(2500));
    assert!(ours.blocks() > 3 * plain.blocks());
}

#[test]
fn validators_that_restart_with_an_empty_relay_take_the_chain_on() {
    // Beside f silent validators the chain stands until each one is back.
    for (count, seed) in [(1, 1), (1, 2), (4, 3), (7, 4)] {
        let scene = |form| Scene {
            corrupt: Corrupt::Down,
            restart: Some((count, ms(3000 + 37 * seed), ms(6000))),
            end: ms(11_000),
            seed,
            ..Scene::new(N, form)
        };
        let (ours, plain) = (run(&scene(relay())), run(&scene(Form::Plain)));
        assert!(ours.resumed(ms(3500)).unwrap() >= ms(2500) && ours.resumed(ms(6000)).unwrap() <= ms(2500));
        assert!(ours.blocks() + 3 >= plain.blocks());
        assert!(ours.bytes(1).1 < 0.1 * plain.bytes(1).0);
    }
}

#[test]
fn stable_leaders_run_over_the_relay_as_well() {
    let draw = Lies { withhold: true, ..DRAW };
    for corrupt in [Corrupt::None, Corrupt::Down, Corrupt::Acting(Votes::OneHolder, draw)] {
        for term in [(4, 0), (4, 2)] {
            let scene = |form| Scene {
                // Cheaters have nothing to ask of plain Simplex.
                corrupt: match (&form, corrupt) {
                    (Form::Plain, Corrupt::Acting(votes, _)) => Corrupt::Acting(votes, Lies::default()),
                    _ => corrupt,
                },
                term: Some(term),
                cut: Some((1, ms(3000), ms(4000))),
                end: ms(9000),
                ..Scene::new(7, form)
            };
            let (ours, plain) = (run(&scene(relay())), run(&scene(Form::Plain)));
            let blocks = (ours.blocks(), plain.blocks());
            assert!(plain.blocked.is_empty());
            assert!(blocks.0 > 15 && 3 * blocks.0 >= 2 * blocks.1, "{corrupt:?} {term:?} {blocks:?}");
            assert!(ours.finalized(0, ours.end) + 8 >= ours.finalized(1, ours.end));
        }
    }
}

#[test]
fn lost_messages_are_made_up_for() {
    let scene = |form| Scene { success: 90, end: ms(11_000), ..Scene::new(N, form) };
    let (ours, mute) = (run(&scene(relay())), run(&scene(mute())));
    assert!(ours.blocks() > 50 && ours.bytes(1).0 < 0.15 * ours.bytes(0).0);
    assert!(ours.blocks() as f64 > 1.5 * mute.blocks() as f64);
}

#[test]
fn observers_follow_with_and_without_votes() {
    for (hears, most) in [(true, 0.1), (false, 2.6)] {
        let ours = run(&Scene { observers: (2, hears), ..Scene::new(N, relay()) });
        assert!(ours.finalized(N, ours.end) + 3 >= ours.finalized(0, ours.end));
        assert!((ours.received[N] as f64) < most * LIST * ours.views());
    }
    let plain = run(&Scene { observers: (2, true), ..Scene::new(N, Form::Plain) });
    assert!(plain.received[N] as f64 > 18.0 * LIST * plain.views());
}

#[test]
fn true_signatures_travel_the_same_way() {
    let lies = Lies { draw: true, withhold: true, ..Lies::default() };
    let scene = Scene { n: 7, end: ms(5000), ..acting(relay(), Votes::OneHolder, lies) };
    let ours = play::<RustCrypto>(&scene);
    assert!(ours.blocked.is_empty() && ours.blocks() > 15 && ours.nullified() == 0);
    assert!(ours.counts.iter().map(|counts| counts.pulled).sum::<u64>() > 10);
}
