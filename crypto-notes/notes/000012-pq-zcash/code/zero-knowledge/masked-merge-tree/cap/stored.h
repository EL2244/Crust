// stored.h: a content with its bodies, its head and its slip, as world.cpp writes it
#pragma once
struct Stored{Content c; u32 nb,na,nh,anchor; u8 salt[32],head[1024],body[160<<10],approval[32<<10];};
